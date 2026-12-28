import FindIndex

/-! Locating the zero and nonzero slacks on the computed chain.
Every test uses the same input word and independence oracle. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
abbrev Instance.AxisIndex (s : Instance) := Axis s.I s.p s.order

abbrev Instance.active (s : Instance) := free s.I s.p s.order
abbrev Instance.fixedCuts (s : Instance) := tight s.I s.p s.order

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h hx

lemma cutTest (k : ∀ i, Fin ((s i).n+1)) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Gate (fun i => (s i).oracle) L x (fun i => decide ((k i).val ∈ (s i).fixedCuts)) := by
  have v := h.slack hx (Positions.prefixMask (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx) hk)
  apply (v.2.equal ((Unary.constant _ hx 0).binary hx) hx).cong
  intro i
  rw [Instance.fixedCuts,←cuts_eq (s i).hm (independence_ok (s i).I)]
  change decide (Int.natAbs (slackZ (independence (s i).I) _ _) = 0) = _
  simp [cutsZ,(k i).isLt]

lemma freeTest (k : ∀ i, Fin ((s i).n+1)) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Gate (fun i => (s i).oracle) L x (fun i => decide ((k i).val ∈ (s i).active)) := by
  apply ((h.cutTest hx k hk).map (!·)).cong
  intro i; simp [Instance.active,free,(k i).isLt,Instance.fixedCuts]

lemma dimensionOf :
    Unary (fun i => (s i).oracle) L x (fun i => (s i).dim) := by
  apply (h.dim hx).succ.filtered hx (fun i => (s i).active) (fun _ => sdiff_subset)
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).freeTest hw j hc

lemma cutCount (hk : Unary (fun i => (s i).oracle) L x f) :
    Unary (fun i => (s i).oracle) L x (fun i => sectionOf (s i).fixedCuts (f i)) := by
  apply (h.dim hx).succ.filtered hx (fun i => ((s i).fixedCuts.filter (· ≤ f i)))
    (fun _ => (filter_subset _ _).trans (filter_subset _ _))
  intro κ p j w hw hi hc
  have a := (hi.seq (h.reindex p)).cutTest hw j hc
  apply (a.two (hc.le ((hk.reindex p).after hi) hw) hw (· && ·)).cong
  intro i; simp

lemma freeCount (hk : Unary (fun i => (s i).oracle) L x f) :
    Unary (fun i => (s i).oracle) L x (fun i => ((s i).active.filter (· < f i)).card) := by
  apply (h.dim hx).succ.filtered hx (fun i => ((s i).active.filter (· < f i)))
    (fun _ => (filter_subset _ _).trans sdiff_subset)
  intro κ p j w hw hi hc
  have a := (hi.seq (h.reindex p)).freeTest hw j hc
  apply (a.two (hc.lt ((hk.reindex p).after hi) hw) hw (· && ·)).cong
  intro i; simp

end Computes
end
end BasisSampling.Program.Tape
