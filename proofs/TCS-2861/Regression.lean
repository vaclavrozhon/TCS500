import Weights

/-! The argument works with every increasing real test, with no sign restriction. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}
variable {r : Order n}

lemma pair_le (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r) (i : Fin n)
    (f : Subsets n → ℝ) (hf : ∀ A B, A ⊆ B → f A ≤ f B) (σ : Order n) :
    weight I p r σ * slack I p (pre σ ((σ i).val+1)) * f ((chosen I σ).erase i)
    ≤ weight I p r (move i σ) * slack I p (pre (move i σ) (move i σ i).val) *
      f ((chosen I (move i σ)).erase i) := by
  rcases lt_or_eq_of_le (show (σ i).val+1 ≤ n from (σ i).isLt) with h | h
  · rw [later _ _ h, ← cancel hc σ (move i σ) _ h.le (same_pre i σ h)]
    exact mul_le_mul_of_nonneg_left (hf _ _ (exchange hm i σ h))
      (mul_nonneg (weight_nonneg hm hp hc σ) (slack_nonneg hm hp _))
  · rw [wrap _ _ h,h,pre_all,pre_zero,slack_full hm hp,slack_empty]
    simp

lemma bias (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r) (i : Fin n)
    (f : Subsets n → ℝ) (hf : ∀ A B, A ⊆ B → f A ≤ f B) :
    ∑ σ, weight I p r σ * (((if i ∈ chosen I σ then (1:ℝ) else 0) - (p i : ℝ)) *
      f ((chosen I σ).erase i)) ≤ 0 := by
  let before := fun σ : Order n => weight I p r σ * slack I p (pre σ (σ i).val) *
    f ((chosen I σ).erase i)
  let after := fun σ : Order n => weight I p r σ * slack I p (pre σ ((σ i).val+1)) *
    f ((chosen I σ).erase i)
  have he : ∑ σ, after σ ≤ ∑ σ, before σ := by
    rw [← Equiv.sum_comp (move i) before]
    exact sum_le_sum fun σ _ => pair_le hm hp hc i f hf σ
  refine le_trans (b := ∑ σ, after σ - ∑ σ, before σ) ?_ (sub_nonpos.mpr he)
  rw [← sum_sub_distrib]
  apply le_of_eq
  refine sum_congr rfl fun σ _ => ?_
  rw [increment hm p σ i]
  dsimp only [after,before]
  ring

/-- Push the normalized order weights through greedy choice. -/
def output (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (B : Subsets n) : ℝ :=
  (∑ σ ∈ univ.filter (fun σ => chosen I σ = B), weight I p r σ) / ∑ σ, weight I p r σ

lemma push (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (g : Subsets n → ℝ) :
    ∑ B, output I p r B * g B =
      (∑ σ, weight I p r σ * g (chosen I σ)) / ∑ σ, weight I p r σ := by
  unfold output
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, ← sum_fiberwise univ (chosen I) (fun σ => weight I p r σ * g (chosen I σ))]
  congr 1
  refine sum_congr rfl fun B _ => sum_congr rfl fun σ hs => ?_
  rw [(mem_filter.mp hs).2]

lemma output_law (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r) :
    law (output I p r) := by
  have hz := partition_pos hm hp hc
  refine ⟨fun B => div_nonneg (sum_nonneg fun σ _ => weight_nonneg hm hp hc σ) hz.le, ?_⟩
  simpa only [mul_one,div_self hz.ne'] using push I p r (fun _ => 1)

lemma output_support (hm : matroid I) (p : Fin n → ℚ) (r : Order n) (S : Subsets n)
    (hs : ¬ Base I S) : output I p r S = 0 := by
  unfold output
  rw [sum_eq_zero, zero_div]
  intro σ h
  exact False.elim (hs ((mem_filter.mp h).2 ▸ chosen_base hm σ))

def WNR (p : Fin n → ℚ) (Q : Subsets n → ℝ) : Prop :=
  ∀ i (f : Subsets n → ℝ), (∀ A B, A ⊆ B → f A ≤ f B) →
    (∑ S ∈ univ.filter (fun S : Subsets n => i ∈ S), Q S * f (S.erase i)) ≤
      (p i:ℝ) * ∑ S, Q S * f (S.erase i)

theorem regression (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r) :
    WNR p (output I p r) := by
  intro i f hf
  let g := fun B : Subsets n => ((if i ∈ B then (1:ℝ) else 0) - (p i : ℝ)) * f (B.erase i)
  have h : ∑ B, output I p r B * g B ≤ 0 := by
    rw [push]
    exact div_nonpos_of_nonpos_of_nonneg (bias hm hp hc i f hf) (partition_pos hm hp hc).le
  apply sub_nonpos.mp
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  apply le_trans _ h
  refine sum_le_sum fun B _ => le_of_eq ?_
  dsimp only [g]
  split <;> ring

theorem marginals (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r) (i : Fin n) :
    marg (output I p r) i = p i := by
  have h1 := regression hm hp hc i (fun _ => 1) (fun _ _ _ => le_rfl)
  have h2 := regression hm hp hc i (fun _ => -1) (fun _ _ _ => le_rfl)
  simp only [mul_neg, mul_one, sum_neg_distrib, (output_law hm hp hc).2, neg_le_neg_iff] at h1 h2
  exact le_antisymm h1 h2

/-- The non-algorithmic part of the platform question, including every boundary face. -/
theorem exists_regressive_law (hm : matroid I) (hp : Promised I p) :
    ∃ Q, law Q ∧ (∀ S, ¬ Base I S → Q S = 0) ∧ (∀ i, marg Q i = p i) ∧ WNR p Q := by
  obtain ⟨r,hc⟩ := has_chain I p
  exact ⟨output I p r, output_law hm hp hc, output_support hm p r,
    marginals hm hp hc, regression hm hp hc⟩

end
end BasisSampling
