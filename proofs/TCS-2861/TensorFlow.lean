import Hybrid

/-! If two components have disagreement comparison constants K and L,
choose which to update with probabilities K/(K+L) and L/(K+L).
The constant for the product is at most K+L. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} {W : α → α → ℝ} {V : β → β → ℝ} {K L : ℕ}

def sweep (μ : α → ℝ) (ν : β → ℝ) (W : α → α → ℝ) (V : β → β → ℝ)
    (K L : ℕ) (i j : α × β) :=
  ((K:ℝ)*left W ν i j + L*right μ V i j)/(K+L : ℝ)

lemma left_sum (h : Bound μ W K) (ν : β → ℝ) (i : α × β) :
    ∑ j, left W ν i j = joint μ ν i := by
  simp only [left,joint,Fintype.sum_prod_type,sum_ite_eq,mem_univ,if_true,←mul_sum,h.row]
  rw [mul_comm]

lemma right_sum (h : Bound ν V L) (μ : α → ℝ) (i : α × β) :
    ∑ j, right μ V i j = joint μ ν i := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [right,joint,sum_ite_eq,mem_univ,if_true,←mul_sum,h.row]

omit [Fintype β] in
lemma left_sym (h : Bound μ W K) (ν : β → ℝ) (i j : α × β) :
    left W ν i j = left W ν j i := by
  by_cases e : i.2 = j.2
  · rw [left,left,if_pos e,if_pos e.symm,h.sym,e]
  · rw [left,left,if_neg e,if_neg (Ne.symm e)]

omit [Fintype α] in
lemma right_sym (h : Bound ν V L) (μ : α → ℝ) (i j : α × β) :
    right μ V i j = right μ V j i := by
  by_cases e : i.1 = j.1
  · rw [right,right,if_pos e,if_pos e.symm,h.sym,e]
  · rw [right,right,if_neg e,if_neg (Ne.symm e)]

lemma sweep_tv (μ : α → ℝ) (ν : β → ℝ) (W : α → α → ℝ) (V : β → β → ℝ)
    (K L : ℕ) (f : α × β → ℝ) :
    tv (sweep μ ν W V K L) f =
      ((K:ℝ)*tv (left W ν) f + L*tv (right μ V) f)/(K+L:ℝ) := by
  simp only [tv,sweep,div_mul_eq_mul_div,add_mul,mul_assoc,sum_add_distrib,←sum_div,←mul_sum]

lemma tensorize (h : Bound μ W K) (g : Bound ν V L) :
    Bound (joint μ ν) (sweep μ ν W V K L) (K+L) := by
  have hp := h.positive
  have hq := g.positive
  have hn : (0:ℝ) < (K:ℝ)+L := by positivity
  refine ⟨joint_law h.prob g.prob,fun i => mul_pos (h.pos _) (g.pos _),?_,?_,?_,
    by omega,?_⟩
  · intro i j
    have e : 0 ≤ left W ν i j := by
      unfold left
      split
      · exact mul_nonneg (g.prob.1 _) (h.nn _ _)
      · exact le_rfl
    have k : 0 ≤ right μ V i j := by
      unfold right
      split
      · exact mul_nonneg (h.prob.1 _) (g.nn _ _)
      · exact le_rfl
    exact div_nonneg (add_nonneg (mul_nonneg (by positivity) e)
      (mul_nonneg (by positivity) k)) hn.le
  · intro i j
    rw [sweep,sweep,left_sym h,right_sym g]
  · intro i
    unfold sweep
    rw [←sum_div,sum_add_distrib,←mul_sum,←mul_sum,left_sum h,right_sum g,←add_mul,
      mul_div_cancel_left₀ _ hn.ne']
  · intro f hf
    have e : 2*tv (left (independent μ) ν) f ≤ K*tv (left W ν) f := by
      rw [tv_left,tv_left,mul_sum,mul_sum]
      apply sum_le_sum
      intro b _
      rw [mul_left_comm,mul_left_comm (K:ℝ)]
      exact mul_le_mul_of_nonneg_left (h.cross _ (fun a => hf (a,b))) (g.prob.1 b)
    have k : 2*tv (right μ (independent ν)) f ≤ L*tv (right μ V) f := by
      rw [tv_right,tv_right,mul_sum,mul_sum]
      apply sum_le_sum
      intro a _
      rw [mul_left_comm,mul_left_comm (L:ℝ)]
      exact mul_le_mul_of_nonneg_left (g.cross _ (fun b => hf (a,b))) (h.prob.1 a)
    rw [sweep_tv,Nat.cast_add,mul_div_cancel₀ _ hn.ne']
    linarith only [e,k,hybrid h.prob g.prob f]

end Tensor
end
end BasisSampling.Walk
