import FlowSum

/-! Divide by the common stationary normalization and put unused
mass on the diagonal. It suffices to count crossings in one direction. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open Finset Atlas500.GroupC
variable {α : Type} [Fintype α] {μ : α → ℝ} {M : α → α → ℝ} {L φ : ℝ}

def completed (μ : α → ℝ) (M : α → α → ℝ) (L : ℝ) (i j : α) : ℝ :=
  M i j / L + if i = j then μ i - (∑ k, M i k) / L else 0

lemma lower_cross (W : α → α → ℝ) (h : ∀ i j, 0 ≤ W i j) (S : Finset α) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j ≤ Walk.tv W (Walk.flag S) := by
  let f := Walk.flag S
  let g (i j : α) := W i j * |f i - f j|
  have hg (i j : α) : 0 ≤ g i j := mul_nonneg (h i j) (abs_nonneg _)
  have he (i : α) (hi : i ∈ S) : ∑ j ∈ Sᶜ, W i j ≤ ∑ j, g i j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ (Sᶜ : Finset α)) (fun j _ _ => hg i j))
    apply sum_congr rfl
    intro j hj
    simp [g,f,Walk.flag,hi,mem_compl.mp hj]
  exact (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => sum_nonneg fun j _ => hg i j))

lemma completed_cross (μ : α → ℝ) (M : α → α → ℝ) (L : ℝ) (S : Finset α) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, completed μ M L i j = (∑ i ∈ S, ∑ j ∈ Sᶜ, M i j) / L := by
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hn : i ≠ j := fun e => mem_compl.mp hj (e ▸ hi)
  simp [completed,hn]

theorem complete_flow (p : law μ) (pos : ∀ i, 0 < μ i) (hL : 0 < L)
    (h₀ : 0 < φ) (h₁ : φ ≤ 1) (hn : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) (hr : ∀ i, ∑ j, M i j ≤ μ i * L)
    (hc : ∀ S : Finset α, (∑ i ∈ S, μ i) ≤ 1/2 →
      4*φ * (∑ i ∈ S, μ i) * L ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, M i j) :
    Walk.Flow μ (completed μ M L) φ := by
  have he (i j : α) : 0 ≤ completed μ M L i j := by
    apply add_nonneg (div_nonneg (hn i j) hL.le)
    split
    · exact sub_nonneg.mpr ((div_le_iff₀ hL).mpr (hr i))
    · exact le_rfl
  refine ⟨p,pos,he,?_,?_,h₀,h₁,?_⟩
  · intro i j
    by_cases h : i = j
    · rw [h]
    · simp [completed,h,Ne.symm h,hs i j]
  · intro i
    unfold completed
    rw [sum_add_distrib,←sum_div]
    simp
  · intro S h
    refine le_trans ?_ (lower_cross _ he S)
    rw [completed_cross]
    exact (le_div_iff₀ hL).mpr (hc S h)

end
end BasisSampling.Geometry
