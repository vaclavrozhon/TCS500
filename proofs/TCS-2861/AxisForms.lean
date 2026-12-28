import FormProgram

/-! Indexed linear combinations over the free axes. These are used
both for the proposed displacement and for its acceptance test. -/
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

lemma Computes.axisSum
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction (fun i => (s i).oracle) L x (fun i => ∑ j, a i j) := by
  have he (i : ι) : (∑ j, a i j) = ∑ j, a i ((s i).layout.symm j) :=
    (Equiv.sum_comp (s i).layout.symm (a i)).symm
  simp_rw [he]
  apply Fraction.sum hx (h.dimensionOf hx)
  intro κ p j w hw hi hc
  exact read p _ hw hi ((hi.seq (h.reindex p)).axisLength hw j hc)

lemma Computes.linear
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex → ℚ) (V : ∀ i, (s i).AxisIndex → Row (m i))
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i)) ∧
      Form (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => V (p i) (j i))) :
    Form (fun i => (s i).oracle) L x (fun i => Row.linear univ (a i) (V i)) := by
  constructor
  · apply h.axisSum hx (fun i j => a i j * (V i j).bias)
    intro κ p j w hw hi hc
    obtain ⟨r,t⟩ := read p j hw hi hc
    exact r.mul t.1 hw
  · intro κ p j w hw hi hc
    apply (hi.seq (h.reindex p)).axisSum hw
      (fun i k => a (p i) k * (V (p i) k).coef (j i))
    intro μ q k z hz hu hk
    obtain ⟨r,t⟩ := read (p ∘ q) k hz (hu.seq (hi.reindex q)) hk
    exact r.mul (t.2 id (fun i => j (q i)) hz (Computes.refl _ hz)
      ((hc.reindex q).after hu)) hz

def AxisForms (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {s : ι → Instance} {m : ι → ℕ} (a : ∀ i, (s i).AxisIndex → Row (m i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))

lemma AxisForms.pull {a : ∀ i, (s i).AxisIndex → Row (m i)}
    (h : AxisForms O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    AxisForms (s:=fun i => s (p i)) (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q j z hz he hc
  exact h (p ∘ q) j hz (he.seq (hi.reindex q)) hc
end
end BasisSampling.Program.Tape
