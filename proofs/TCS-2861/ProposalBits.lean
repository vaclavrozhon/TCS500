import WalkEvaluator

/-! Size bounds for the rows constructed at each step. They are
uniform over the previous order and over all comparison results. -/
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

def shiftBits (k : ℕ) := 28 + 6*k
def moveBits (k : ℕ) :=
  k*(rowBudget k+1+1) + k*(rowBudget k+shiftBits k+1) + 1

lemma slack_bits (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (S : Subsets n) :
    Fits (rowBudget (N p)) (querySlack O p S) := by
  simpa only [querySlack,rank_eq hm ho,slackQ] using slackQ_bits I p S

lemma query_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (i j : Axis I p r) :
    Fits (rowBudget (N p)) (queryCell O τ σ i j) :=
  ((changeQ_bits hm hp τ σ i j).mul (slack_bits hm ho p _).inv).mono (by omega)

lemma offset_bits (k : ℕ) (s : Bool) (i : Fin m) :
    (offset k s i).Bounded (shiftBits k) := by
  have ha : Fits 1 (if s then 2 else -2) := by split <;> first | exact Fits.two | exact Fits.two.neg
  exact (((Row.project_bits i).times (Fits.two.mul (width_size k))).plus
    (Row.Bounded.scalar ((ha.mul (width_size k)).sub (width_size k)))).mono
      (by unfold shiftBits; omega)

lemma interval_bits (a : Fin d → Fin m) (t : Fin d → ℕ) (i : Fin d) :
    (Spacings.interval a t i).Bounded 1 := by
  simp only [Spacings.interval,Spacings.projection]
  split
  · exact (Row.project_bits _).minus (Row.project_bits _)
  · exact (Row.project_bits _).minus (Row.Bounded.scalar (Fits.zero 0))

lemma propose_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (t : Fin d → ℕ) (i : Axis I p r) :
    (propose O τ σ c e a s t i).Bounded (moveBits (N p)) := by
  have h₁ := Row.linear_bits univ (queryCell O τ σ i)
    (fun j => Spacings.interval (fun k => a (.inl k)) t (e j))
    (fun j _ => query_bits hm ho hp τ σ i j) (fun _ _ => interval_bits _ _ _)
  have h₂ := Row.linear_bits univ (queryFrame O τ c i)
    (fun j => offset (N p) s (a (.inr (e j))))
    (fun j _ => query_bits hm ho hp τ (c j).1 i (c j).2) (fun _ _ => offset_bits _ _ _)
  refine (h₁.plus h₂).mono ?_
  rw [card_univ]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (axis_size I p r))
    (Nat.mul_le_mul_right _ (axis_size I p r))) _
end
end BasisSampling.Program.Minimize
