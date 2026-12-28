import WalkRule

/-! All random steps, including the ordinary walk, are now accounted
for by the Lean reduction. It remains to implement deterministic
routines on the fixed finite controller and prove their clocks. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan BitsDraw Rare _root_.BasisSampling.Program.Stream

namespace Rule
variable {τ : Admissible I p r} {c : Choice I p r} {e : Axis I p r ≃ Fin d}
    (R : Rule τ c e)

def plan := repeatPlan R.advance (ref I p r) (stepsNeeded p (precise (encode p)))

lemma work_le : R.plan.threshold ≤ work (encode p).length :=
  threshold_le e _ (repeat_depth (ref I p r) _ R.depth_advance _)

lemma plan_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    R.plan.chance = (counted hm hp hr τ c hn hs).approx (precise (encode p)) := by
  have hi (j : Admissible I p r) : BitsDraw.initial j = if ref I p r = j then 1 else 0 := by
    simp [BitsDraw.initial,BitsDraw.seed,eq_comm]
  exact funext (repeat_chance _ _ _ _ hi (R.advance_law hm hp hr hn hs) _)

end Rule

variable {Q S T V : Type}
def Routines (H : Block 3 T) (F : Block 3 V) (U : Block 3 S) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hm : matroid I) (hp : Promised I p) :=
  let r := chainOrder I p
  let τ := ref I p r
  let hr := maximal_order hm hp
  ∃ (c : Choice I p r) (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let z := counted hm hp hr τ c hn hs
    let x := encode p
    let t := z.table hm hp hr (precise x) xs hu hall
    (∃ (d : ℕ) (e : Axis I p r ≃ Fin d) (R : Rule τ c e), Evaluates H F R.plan a b) ∧
    ∃ (y : Bits) (v : Bool) (s d : ℕ),
      Exec U (ask I) (buffer x false []) (state y v t.bits []) s ∧
      Decoder P (ask I) t y v d ∧ Scale (x.length+2) K s ∧ Scale (x.length+2) K d

theorem reduce_to_routines [Fintype Q] [Fintype S] [Fintype T] [Fintype V]
    (H : Block 3 T) (F : Block 3 V) (U : Block 3 S) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p), Routines H F U P a b K I p hm hp) :
    Atlas500.GroupC.TCS2861 := by
  obtain ⟨A,B,hAB⟩ := ordinary_draw (U:=H) (P:=F) a b
  apply reduce_to_executions (BitsDraw.sample H F) U P A B K
  intro n hn I p hm hp
  obtain ⟨c,hc,hs,xs,hu,hall,⟨d,e,R,hR⟩,hrest⟩ := h n hn I p hm hp
  refine ⟨c,hc,hs,xs,hu,hall,?_,hrest⟩
  have he := hAB _ R.work_le hR
  rw [R.plan_law hm hp (maximal_order hm hp) hc hs] at he
  exact he

end Polar
end
end BasisSampling.Program
