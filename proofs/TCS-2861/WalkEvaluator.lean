import SequenceTest

/-! Evaluate the ordinary branch directly on a grid prefix. The
calculation uses one order, two comparison tables and one scalar
test per proposed move. No branching tree is constructed. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
variable {b : ℕ}

def readRanks {ι : Type} [Fintype ι] [LinearOrder ι]
    (v : ι → Row m) (x : Grid m b) : Option (ι → ℕ) :=
  (readTests (difference v) x (pairs ι) (fun _ => false)).map ranks

def selectAt (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) (x : Grid m b) : Option (Admissible I p r) :=
  (readRanks (scoreRow τ v) x).bind fun u =>
    let σ := orderedTile hm ho p r u
    (test (cap O τ σ v) x).map fun a => if a then σ else i

lemma scalar_probe {α : Type} (u : Row m) (x : Grid m b) (y z : α) :
    (Plan.ask u (.leaf y) (.leaf z)).probe x =
      (test u x).map fun h => if h then y else z := by
  rw [Plan.probe]
  cases test u x with
  | none => rfl
  | some h => cases h <;> rfl

lemma select_probe (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) (x : Grid m b) :
    (selectTree hm ho τ i v).probe x = selectAt hm ho τ i v x := by
  simp only [selectTree,compare_probe,scalar_probe,selectAt,readRanks,Option.bind_map,Function.comp_def]

def moveAt (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (s : Bool) (x : Grid (2*d) b) :=
  (readRanks (firstBatch (twin d)) x).bind fun t =>
    selectAt hm ho τ i (propose O τ i c e (twin d) s t) x

lemma move_probe (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (s : Bool) (x : Grid (2*d) b) :
    (directionTree hm ho τ i c e (twin d) s).probe x = moveAt hm ho τ i c e s x := by
  simp only [directionTree,compare_probe,select_probe,moveAt,readRanks,Option.bind_map,Function.comp_def]

def stepAt (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (i : Admissible I p r)
    (x : Grid (2*d+1+1) b) : Option (Admissible I p r) :=
  (half x).bind fun stay =>
    if stay then some i else
    (half (x ∘ Fin.succ)).bind fun s => moveAt hm ho τ i c e s ((x ∘ Fin.succ) ∘ Fin.succ)

lemma step_probe (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (i : Admissible I p r) (x : Grid (2*d+1+1) b) :
    ((explicitRule hm ho hp τ c hd e).advance i).probe x = stepAt hm ho τ c e i x := by
  rw [Rule.advance,blend_probe,stepAt]
  congr 1
  funext stay
  cases stay with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,if_false,blend_probe]
    congr 1
    funext s
    cases s <;> exact move_probe _ _ _ _ _ _ _ _

open BitsDraw Rare

theorem path_probe (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d)
    (x : Grid ((2*d+1+1)*stepsNeeded p (precise (encode p))) b) :
    (explicitRule hm ho hp τ c hd e).plan.probe x =
      successive (stepAt hm ho τ c e) (ref I p r) (stepsNeeded p (precise (encode p))) x :=
  repeat_probe _ _ (step_probe hm ho hp τ c hd e) _ _ _

end
end BasisSampling.Program.Minimize
