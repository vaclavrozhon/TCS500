import PlanDraw

/-! A fixed choice of one-step trees gives a specific tree for
the entire walk. The tree is defined by composition. The evaluation
algorithm need only store the current order and the prefixes of
the random coordinates. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
open Atlas500.GroupC

def repeatPlan (f : α → Plan n α) (i : α) : (m : ℕ) → Plan (n*m) α
  | 0 => .leaf i
  | k+1 => chain (finSumFinEquiv.trans (finCongr (Nat.mul_succ n k).symm))
      (repeatPlan f i k) f

lemma repeat_depth {f : α → Plan n α} (i : α) (k : ℕ) (h : ∀ j, (f j).depth ≤ k)
    (m : ℕ) : (repeatPlan f i m).depth ≤ k*m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [repeatPlan,Nat.mul_succ k]
    exact depth_chain _ _ _ ih h

theorem repeat_chance [Fintype α] [DecidableEq α] {f : α → Plan n α}
    (i : α) (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ)
    (hi : ∀ j, v j = if i = j then 1 else 0)
    (h : ∀ j l, (f j).chance l = lazyRow μ W j l)
    (m : ℕ) (l : α) :
    (repeatPlan f i m).chance l = Walk.iterate μ W v m l := by
  induction m generalizing l with
  | zero =>
    rw [Walk.iterate,hi,repeatPlan]
    by_cases hil : i = l <;> simp [chance,region,answer,hil,vol,measureReal_def,unit_measure]
  | succ m ih =>
    rw [repeatPlan,chance_chain,←propagate]
    exact Finset.sum_congr rfl fun j _ => by rw [ih,h]

end BasisSampling.Geometry.Exact.Binary.Plan
