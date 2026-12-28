import Precision

/-! No assumption that the iterates are distributions is needed. The input
here is the stationary flow of the nonlazy proposals. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def iterate (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ) : ℕ → α → ℝ
  | 0 => v
  | t+1 => fun i => (iterate μ W v t i + ∑ j, W j i * (iterate μ W v t j / μ j)) / 2

lemma iter_law (h : Flow μ W φ) {v : α → ℝ} (hv : law v) (t : ℕ) :
    law (iterate μ W v t) := by
  induction t with
  | zero => exact hv
  | succ k ih =>
    let w := iterate μ W v k
    have hh : ∑ i, ∑ j, W j i * (w j / μ j) = 1 := by
      rw [sum_comm]
      refine Eq.trans ?_ ih.2
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul,h.row,mul_div_cancel₀ _ (h.pos j).ne']
    refine ⟨fun i => ?_,?_⟩
    · rw [iterate]
      exact div_nonneg (add_nonneg (ih.1 i)
        (sum_nonneg fun j _ => mul_nonneg (h.nn j i)
          (div_nonneg (ih.1 j) (h.prob.1 j)))) (by norm_num)
    · rw [iterate,← sum_div,sum_add_distrib,ih.2,hh]; norm_num

theorem finite_walk_correction (h : Flow μ W φ) {v : α → ℝ} (hv : law v) {B q T : ℕ}
    (hmin : ∀ i, dyad B ≤ μ i) (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) :
    let ν := iterate μ W v T
    (∀ i, |ν i - μ i| ≤ dyad q * μ i) ∧ law (residual μ ν (dyad q)) ∧
      ∀ i, (1-dyad q)*ν i + dyad q * residual μ ν (dyad q) i = μ i := by
  have hs : ∀ t, stepLaw μ W (iterate μ W v t) (iterate μ W v (t+1)) := fun _ _ => rfl
  exact ⟨pointwise h _ (iter_law h hv) hs hmin ht,perfect h _ (iter_law h hv) hs hmin ht⟩
end
end BasisSampling.Walk
