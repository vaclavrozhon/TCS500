import BlendPlan

/-! A fair direction followed by a fair holding choice gives the
lazy kernel. Row normalization also accounts for proposals that
stay in the original tile or leave the body. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Atlas500.GroupC Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {α : Type} [Fintype α]
variable {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

lemma fill_row (h : Walk.Flow μ W φ) (t : Plan n α) (i : α)
    (ht : ∀ j, i ≠ j → t.chance j = W i j / μ i) (j : α) :
    t.chance j = W i j / μ i := by
  by_cases hij : i = j
  · subst j
    have hu : ∑ j, W i j / μ i = 1 := by rw [←sum_div,h.row,div_self (h.pos i).ne']
    have hv := t.chance_law.2
    rw [←sum_erase_add _ _ (mem_univ i)] at hu hv
    have he : ∑ j ∈ univ.erase i, t.chance j = ∑ j ∈ univ.erase i, W i j / μ i :=
      sum_congr rfl fun j hj => ht j (mem_erase.mp hj).1.symm
    rw [he] at hv
    exact add_left_cancel (hv.trans hu.symm)
  · exact ht j hij

def lazyRow (μ : α → ℝ) (W : α → α → ℝ) (i j : α) :=
  ((if i = j then 1 else 0) + W i j / μ i)/2

lemma hold (h : Walk.Flow μ W φ) (t : Plan n α) (i : α)
    (ht : ∀ j, i ≠ j → t.chance j = W i j / μ i) (j : α) :
    (blend (.leaf i) t).chance j = lazyRow μ W i j := by
  have he : (leaf (n:=n) i).chance j = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · simp [chance,region,answer,hij,vol,measureReal_def,unit_measure]
    · simp [chance,region,answer,hij,vol,measureReal_def]
  rw [chance_blend,he,fill_row h t i ht,lazyRow]

lemma expectation (μ : α → ℝ) (W : α → α → ℝ) (v g : α → ℝ) (k : ℕ) :
    ∑ i, Walk.iterate μ W v k i * (∑ j, lazyRow μ W i j * g j) =
      ∑ j, Walk.iterate μ W v (k+1) j * g j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Walk.iterate]
  simp only [lazyRow,div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,
    mul_div_assoc',mul_add,mul_ite,mul_zero,Finset.sum_mul]
  rw [←sum_div,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

end
end BasisSampling.Geometry.Exact.Binary.Plan
