import ClassifierProgram

/-! A rational comparison on a grid cell. The first flag says that
the comparison is settled. When it is not, the second flag is set
to false and is ignored by the sampler. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

def Digits (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {m b : ι → ℕ}
    (a : ∀ i, Grid (m i) (b i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (m (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => (a (p i) (j i)).val)

lemma Digits.pull (h : Digits O L x D) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Digits (fun i => O (p i)) (fun i => L (p i)) w (fun i => D (p i)) := by
  intro μ q j z hz he hc
  exact h (p ∘ q) j hz (he.seq (hi.reindex q)) hc

lemma Digits.rest {a : ∀ i, Grid (m i + 1) (b i)} (h : Digits O L x a) :
    Digits O L x (fun i => a i ∘ Fin.succ) := by
  intro κ p j w hw hi hc
  exact h p (fun i => (j i).succ) hw hi hc.succ

def Verdict (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (a : ι → Option Bool) :=
  Gate O L x (fun i => (a i).isSome) ∧ Gate O L x (fun i => (a i).getD false)

lemma Form.value (h : Form O L x u) (hx : Sized L x) (hm : Unary O L x m)
    (hb : Natural O L x b) (hd : Digits O L x D) :
    Fraction O L x (fun i => Binary.score (u i) (D i)) := by
  apply Fraction.add ((hb.rat hx).mul h.1 hx) _ hx
  apply Fraction.sum hx hm
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).mul ((hd p j hw hi hc).rat hw) hw

lemma Form.variation (h : Form O L x u) (hx : Sized L x) (hm : Unary O L x m) :
    Fraction O L x (fun i => Binary.variation (u i)) := by
  apply Fraction.sum hx hm
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).abs hw

theorem Form.compare (h : Form O L x u) (hx : Sized L x) (hm : Unary O L x m)
    (hb : Natural O L x b) (hd : Digits O L x D) :
    Verdict O L x (fun i => Binary.test (u i) (D i)) := by
  have a := h.value hx hm hb hd
  have r := h.variation hx hm
  have z := Fraction.constant O hx 0
  have ready : Gate O L x (fun i => !(decide (ambiguous (u i) (D i)))) := by
    apply ((z.less r hx).two (r.less (a.abs hx) hx) hx (fun p q => !(p && !q))).cong
    intro i
    simp [ambiguous,←not_lt]
  constructor
  · apply ready.cong
    intro i
    by_cases w : ambiguous (u i) (D i) <;> simp [Binary.test,w]
  · apply (ready.two (a.less z hx) hx (fun p q => p && !q)).cong
    intro i
    by_cases w : ambiguous (u i) (D i) <;> simp [Binary.test,w,←not_lt]

lemma Digits.half {a : ∀ i, Grid (m i + 1) (b i)} (h : Digits O L x a)
    (hx : Sized L x) (hm : Unary O L x m) (hb : Natural O L x b) :
    Verdict O L x (fun i => Plan.half (a i)) := by
  have q := Form.project hx (fun i => (0 : Fin (m i+1))) (Unary.constant O hx 0)
  exact (q.minus (Form.scalar (Fraction.constant O hx (1/2))) hx).compare hx hm.succ hb h
end
end BasisSampling.Program.Tape
