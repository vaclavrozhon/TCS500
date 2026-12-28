import BlockCut

/-! A coordinate change between two independent product samples can be
split into two single-coordinate changes via a hybrid sample. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} {W : α → α → ℝ} {V : β → β → ℝ} {K L : ℕ}

def joint (μ : α → ℝ) (ν : β → ℝ) (i : α × β) := μ i.1 * ν i.2
def left (W : α → α → ℝ) (ν : β → ℝ) (i j : α × β) :=
  if i.2 = j.2 then ν i.2 * W i.1 j.1 else 0
def right (μ : α → ℝ) (V : β → β → ℝ) (i j : α × β) :=
  if i.1 = j.1 then μ i.1 * V i.2 j.2 else 0

lemma joint_law (hm : law μ) (hn : law ν) : law (joint μ ν) := by
  refine ⟨fun i => mul_nonneg (hm.1 i.1) (hn.1 i.2),?_⟩
  simp only [joint,Fintype.sum_prod_type,←mul_sum,hn.2,mul_one,hm.2]

lemma tv_left (W : α → α → ℝ) (ν : β → ℝ) (f : α × β → ℝ) :
    tv (left W ν) f = ∑ b, ν b * tv W (fun a => f (a,b)) := by
  simp only [tv,Fintype.sum_prod_type,left,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    if_true,mul_assoc,mul_sum]
  rw [sum_comm]

lemma tv_right (μ : α → ℝ) (V : β → β → ℝ) (f : α × β → ℝ) :
    tv (right μ V) f = ∑ a, μ a * tv V (fun b => f (a,b)) := by
  simp only [tv,Fintype.sum_prod_type,right,ite_mul,zero_mul,mul_assoc,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]

lemma hybrid (hm : law μ) (hn : law ν) (f : α × β → ℝ) :
    tv (independent (joint μ ν)) f ≤
      tv (left (independent μ) ν) f + tv (right μ (independent ν)) f := by
  let a (i j : α × β) := independent (joint μ ν) i j *
    |f i - f (j.1,i.2)|
  let b (i j : α × β) := independent (joint μ ν) i j *
    |f (j.1,i.2) - f j|
  have e : (∑ i, ∑ j, a i j) = tv (left (independent μ) ν) f := by
    rw [tv_left]
    simp only [Fintype.sum_prod_type,a,independent,joint,tv]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [←sum_mul,←mul_sum,←mul_sum,hn.2]
    ring
  have g : (∑ i, ∑ j, b i j) = tv (right μ (independent ν)) f := by
    rw [tv_right]
    simp only [Fintype.sum_prod_type,b,independent,joint,tv]
    have rearrange (F : α → β → α → β → ℝ) :
        (∑ x, ∑ y, ∑ z, ∑ t, F x y z t) = ∑ z, ∑ y, ∑ t, ∑ x, F x y z t := by
      conv_lhs =>
        arg 2; ext x; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [sum_comm]
      exact sum_congr rfl (fun y _ => sum_comm)
    rw [rearrange]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [←sum_mul,←sum_mul,←sum_mul,hm.2]
    ring
  rw [←e,←g,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold a b
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
    (mul_nonneg ((joint_law hm hn).1 i) ((joint_law hm hn).1 j))

end Tensor
end
end BasisSampling.Walk
