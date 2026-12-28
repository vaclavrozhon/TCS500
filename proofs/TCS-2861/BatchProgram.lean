import BatchVerdict

/-! Computing the success flag and all ranks of a comparison batch.
The ranks count strictly smaller values, so ties remain ties. -/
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
variable {a : ∀ i, Fin (f i) → Row (m i)}

def Batch (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f m : ι → ℕ} (a : ∀ i, Fin (f i) → Row (m i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))

namespace Batch

lemma pull (h : Batch O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Batch (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q j z hz he hc
  exact h (p ∘ q) j hz (he.seq (hi.reindex q)) hc

variable (h : Batch O L x a) (hx : Sized L x) (hm : Unary O L x m)
    (hf : Unary O L x f) (hb : Natural O L x b) (hd : Digits O L x D)

include h hx hm hb hd in
lemma pair (j k : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Verdict O L x (fun i => Binary.test (difference (a i) (j i,k i)) (D i)) := by
  have v := h id k hx (Computes.refl _ hx) hk
  have u := h id j hx (Computes.refl _ hx) hj
  exact (v.minus u hx).compare hx hm hb hd

include h hx hm hf hb hd in
theorem ready : Gate O L x (fun i => decide (allReady (a i) (D i))) := by
  unfold allReady
  refine Gate.cong (Gate.allFin hx hf
    (fun i j => ∀ k, (Binary.test (difference (a i) (j,k)) (D i)).isSome = true) ?_)
    (by intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq])
  intro κ p j w hw hi hc
  refine Gate.cong (Gate.allFin hw ((hf.reindex p).after hi)
    (fun i k => (Binary.test (difference (a (p i)) (j i,k)) (D (p i))).isSome = true) ?_)
    (by intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq])
  intro μ q k z hz hu hk
  have e := hu.seq (hi.reindex q)
  have he := Batch.pair (a:=fun i => a (p (q i))) (D:=fun i => D (p (q i))) (h.pull (p ∘ q) e) hz ((hm.reindex (p ∘ q)).after e)
    ((hb.reindex (p ∘ q)).after e) (hd.pull (p ∘ q) e)
    (fun i => j (q i)) k ((hc.reindex q).after hu) hk
  apply he.1.cong
  intro i; simp

include h hx hm hf hb hd in
lemma rank (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Unary O L x (fun i => batchRanks (a i) (D i) (j i)) := by
  let S := fun i => univ.filter (fun k =>
    (Binary.test (difference (a i) (j i,k)) (D i)).getD false = false)
  have he : Mask O L x S := by
    apply hf.vector hx (fun i k => decide (k ∈ S i))
    intro κ p k w hw hi hc
    have r := Batch.pair (a:=fun i => a (p i)) (D:=fun i => D (p i)) (h.pull p hi) hw ((hm.reindex p).after hi)
      ((hb.reindex p).after hi) (hd.pull p hi)
      (fun i => j (p i)) k ((hj.reindex p).after hi) hc
    apply (r.2.map (!·)).cong
    intro i; simp [S]
  exact he.cardinal hx

include h hm hf hb hd in
lemma ordering : Comparable O L x (fun i => batchRanks (a i) (D i)) := by
  intro κ p j k w hw hi hj hk
  have q := Batch.rank (a:=fun i => a (p i)) (D:=fun i => D (p i)) (h.pull p hi) hw ((hm.reindex p).after hi) ((hf.reindex p).after hi)
    ((hb.reindex p).after hi) (hd.pull p hi)
  exact (q j hj).lt (q k hk) hw
end Batch
end
end BasisSampling.Program.Tape
