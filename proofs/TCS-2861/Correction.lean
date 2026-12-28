import Machine

/-! Exact correction for a finite distribution. No sampling access to
the transition matrix is assumed in these algebraic statements. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {α : Type} [Fintype α] {μ ν : α → ℝ} {δ : ℝ}

def residual (μ ν : α → ℝ) (δ : ℝ) (x : α) : ℝ :=
  (μ x - (1-δ)*ν x) / δ

theorem correct (hm : law μ) (hn : law ν) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hrel : ∀ x, ν x - μ x ≤ δ * μ x) :
    law (residual μ ν δ) ∧ ∀ x, (1-δ)*ν x + δ*residual μ ν δ x = μ x := by
  refine ⟨⟨fun x => div_nonneg (sub_nonneg.mpr ?_) hd.le, ?_⟩,fun x => ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hrel x) (sub_nonneg.mpr hd1)
    nlinarith [mul_nonneg (sq_nonneg δ) (hm.1 x)]
  · unfold residual
    rw [← sum_div, sum_sub_distrib, ← mul_sum, hm.2, hn.2]
    field_simp
    ring
  · unfold residual
    field_simp
    ring

/-- A bound in the squared norm used by the walk yields the required
pointwise error, including on the rarest state. -/
theorem relative_of_energy (hm : ∀ x, 0 < μ x) (hd : 0 < δ)
    {m : ℝ} (hmin : ∀ x, m ≤ μ x)
    (h : ∑ x, (ν x - μ x)^2 / μ x ≤ m*δ^2) (x : α) :
    |ν x - μ x| ≤ δ * μ x := by
  have ha := hm x
  have he : (ν x - μ x)^2 / μ x ≤ μ x * δ^2 :=
    (single_le_sum (f := fun i => (ν i - μ i)^2 / μ i)
      (fun i _ => div_nonneg (sq_nonneg _) (hm i).le) (mem_univ x)).trans
        (h.trans (mul_le_mul_of_nonneg_right (hmin x) (sq_nonneg _)))
  have hb := (div_le_iff₀ ha).mp he
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith

/-- Total mass on any family of outputs after the correction. -/
theorem mixture (hm : law μ) (hn : law ν) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hrel : ∀ x, ν x - μ x ≤ δ * μ x) (A : Finset α) :
    (1-δ)*(∑ x ∈ A, ν x) + δ*(∑ x ∈ A, residual μ ν δ x) = ∑ x ∈ A, μ x := by
  rw [mul_sum,mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => (correct hm hn hd hd1 hrel).2 x
end
end BasisSampling
