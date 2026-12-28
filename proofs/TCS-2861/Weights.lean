import Exchange

/-! Boundary points. Keep every tight prefix of one maximal chain fixed.
The remaining prefix slacks supply the denominators. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}

def tight (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : Finset ℕ :=
  (range (n+1)).filter fun k => slack I p (pre r k) = 0

def compatible (I : Subsets n → Prop) (p : Fin n → ℚ) (r σ : Order n) : Prop :=
  ∀ k ∈ tight I p r, pre σ k = pre r k

def MaxChain (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : Prop :=
  ∀ σ, compatible I p r σ → tight I p σ ⊆ tight I p r

lemma has_chain (I : Subsets n → Prop) (p : Fin n → ℚ) : ∃ r, MaxChain I p r := by
  obtain ⟨r,_,h⟩ := univ.exists_max_image (fun r => (tight I p r).card) univ_nonempty
  refine ⟨r, fun σ hs => ?_⟩
  have sub : tight I p r ⊆ tight I p σ := by
    intro k hk
    obtain ⟨hi,hz⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hi,by rw [hs k hk, hz]⟩
  exact (eq_of_subset_of_card_le sub (h σ (mem_univ σ))).symm.subset

def free (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  range (n+1) \ tight I p r

open scoped Classical in
def weight (I : Subsets n → Prop) (p : Fin n → ℚ) (r σ : Order n) : ℝ :=
  if compatible I p r σ then ∏ k ∈ free I p r, (slack I p (pre σ k))⁻¹ else 0

variable {r : Order n}

lemma not_tight (hc : MaxChain I p r) {σ : Order n} (hs : compatible I p r σ)
    {k : ℕ} (hk : k ∈ free I p r) : slack I p (pre σ k) ≠ 0 := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hk
  exact fun e => h2 (hc σ hs (mem_filter.mpr ⟨h1,e⟩))

lemma weight_pos (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r)
    {σ : Order n} (hs : compatible I p r σ) : 0 < weight I p r σ := by
  rw [weight,if_pos hs]
  apply prod_pos
  exact fun k hk => inv_pos.mpr (lt_of_le_of_ne (slack_nonneg hm hp _) (not_tight hc hs hk).symm)

lemma weight_nonneg (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r)
    (σ : Order n) : 0 ≤ weight I p r σ := by
  by_cases hs : compatible I p r σ
  · exact (weight_pos hm hp hc hs).le
  · rw [weight,if_neg hs]

lemma partition_pos (hm : matroid I) (hp : Promised I p) (hc : MaxChain I p r) :
    0 < ∑ σ, weight I p r σ :=
  sum_pos' (fun σ _ => weight_nonneg hm hp hc σ)
    ⟨r,mem_univ _,weight_pos hm hp hc (fun _ _ => rfl)⟩

lemma zero_at_tight {k : ℕ} (hk : k ∈ tight I p r) (σ : Order n) :
    weight I p r σ * slack I p (pre σ k) = 0 := by
  by_cases hs : compatible I p r σ
  · rw [hs k hk,(mem_filter.mp hk).2,mul_zero]
  · rw [weight,if_neg hs,zero_mul]

lemma remove_factor (hc : MaxChain I p r) {σ : Order n} (hs : compatible I p r σ)
    {k : ℕ} (hk : k ∈ free I p r) :
    weight I p r σ * slack I p (pre σ k) =
    ∏ j ∈ (free I p r).erase k, (slack I p (pre σ j))⁻¹ := by
  rw [weight, if_pos hs, ← prod_erase_mul _ _ hk, mul_assoc,
    inv_mul_cancel₀ (not_tight hc hs hk), mul_one]

lemma cancel (hc : MaxChain I p r) (σ τ : Order n) (k : ℕ) (hkn : k ≤ n)
    (he : ∀ j, j ≠ k → pre σ j = pre τ j) :
    weight I p r σ * slack I p (pre σ k) = weight I p r τ * slack I p (pre τ k) := by
  by_cases ht : k ∈ tight I p r
  · rw [zero_at_tight ht,zero_at_tight ht]
  have hk : k ∈ free I p r := mem_sdiff.mpr ⟨mem_range.mpr (by omega), ht⟩
  have he' : ∀ j ∈ tight I p r, pre σ j = pre τ j :=
    fun j hj => he j (fun e => ht (e ▸ hj))
  have eq : compatible I p r σ ↔ compatible I p r τ :=
    ⟨fun ha j hj => (he' j hj).symm.trans (ha j hj),
     fun hb j hj => (he' j hj).trans (hb j hj)⟩
  by_cases hs : compatible I p r σ
  · rw [remove_factor hc hs hk,remove_factor hc (eq.mp hs) hk]
    refine prod_congr rfl fun j hj => ?_
    rw [he j (mem_erase.mp hj).1]
  · rw [weight,weight,if_neg hs,if_neg (mt eq.mpr hs),zero_mul,zero_mul]

end
end BasisSampling
