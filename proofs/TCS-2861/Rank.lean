import Definitions.Def_TCS500_C_Algorithms
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! Ranks and feasible points using the platform's independence axioms. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}

def Base (I : Subsets n → Prop) (A : Subsets n) : Prop :=
  I A ∧ ∀ T, A ⊂ T → ¬I T

def marg (Q : Subsets n → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Subsets n => i ∈ S), Q S

def Promised (I : Subsets n → Prop) (p : Fin n → ℚ) : Prop :=
  ∃ Q, law Q ∧ (∀ S, ¬Base I S → Q S = 0) ∧ ∀ i, marg Q i = p i

def Best (I : Subsets n → Prop) (S A : Subsets n) : Prop :=
  A ⊆ S ∧ I A ∧ ∀ B, B ⊆ S → I B → B.card ≤ A.card

def rk (I : Subsets n → Prop) (S : Subsets n) : ℕ := by
  classical
  exact (S.powerset.filter I).sup Finset.card

lemma rk_ge {A S : Subsets n} (h : A ⊆ S) (hi : I A) : A.card ≤ rk I S := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h, hi⟩)

lemma Best.eq {A S : Subsets n} (h : Best I S A) : rk I S = A.card := by
  classical
  apply le_antisymm _ (rk_ge h.1 h.2.1)
  apply Finset.sup_le
  intro B hB
  have hh := mem_filter.mp hB
  exact h.2.2 _ (mem_powerset.mp hh.1) hh.2

lemma best_of_max {A S : Subsets n} (hm : matroid I) (ha : A ⊆ S) (hi : I A)
    (hx : ∀ i ∈ S, i ∉ A → ¬ I (insert i A)) : Best I S A := by
  refine ⟨ha, hi, fun B hb hB => le_of_not_gt fun h => ?_⟩
  obtain ⟨i,hiB,hiA,hh⟩ := hm.2.2 _ _ hi hB h
  exact hx _ (hb hiB) hiA hh

lemma Best.block {S A : Subsets n} (h : Best I S A) (i : Fin n) (hi : i ∈ S) (ha : i ∉ A) :
    ¬ I (insert i A) := by
  intro h'
  have := h.2.2 _ (insert_subset hi h.1) h'
  simp [card_insert_of_notMem ha] at this

lemma Base.best {A : Subsets n} (hm : matroid I) (h : Base I A) : Best I univ A := by
  apply best_of_max hm (subset_univ A) h.1
  intro i _ hi
  exact h.2 _ (ssubset_insert hi)

lemma Best.base {A : Subsets n} (h : Best I univ A) : Base I A :=
  ⟨h.2.1,fun B hb hi => (not_lt_of_ge (h.2.2 B (subset_univ B) hi)) (card_lt_card hb)⟩

lemma Best.augment {S A : Subsets n} (h : Best I S A) (hm : matroid I)
    (i : Fin n) (_hi : i ∉ S) (ok : I (insert i A)) : Best I (insert i S) (insert i A) := by
  apply best_of_max hm (insert_subset_insert i h.1) ok
  intro j hj hj' hij
  have hne : j ≠ i := fun e => hj' (mem_insert.mpr (.inl e))
  exact h.block _ ((mem_insert.mp hj).resolve_left hne) (fun e => hj' (mem_insert.mpr (.inr e)))
    (hm.2.1 _ _ (insert_subset_insert j (subset_insert i A)) hij)

lemma Best.skip {S A : Subsets n} (h : Best I S A) (hm : matroid I)
    (i : Fin n) (bad : ¬ I (insert i A)) : Best I (insert i S) A := by
  apply best_of_max hm (h.1.trans (subset_insert i S)) h.2.1
  intro j hj hj'
  rcases mem_insert.mp hj with rfl | hj
  · exact bad
  · exact h.block _ hj hj'

lemma Best.test {S A : Subsets n} (h : Best I S A) (hm : matroid I) (i : Fin n)
    (hi : i ∉ S) : rk I S < rk I (insert i S) ↔ I (insert i A) := by
  by_cases ok : I (insert i A)
  · rw [h.eq,(h.augment hm i hi ok).eq,card_insert_of_notMem (fun hx => hi (h.1 hx))]
    exact iff_of_true (Nat.lt_succ_self _) ok
  · rw [h.eq,(h.skip hm i ok).eq]
    simp [ok]

def slack (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) : ℝ :=
  (rk I S : ℝ) - ∑ i ∈ S, (p i : ℝ)

lemma expected_card (Q : Subsets n → ℝ) (h : ∀ i, marg Q i = p i) (S : Subsets n) :
    ∑ i ∈ S, (p i : ℝ) = ∑ B, Q B * ((S ∩ B).card : ℝ) := by
  simp_rw [← h, marg, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  have eq : S.filter (fun i => i ∈ B) = S ∩ B := by ext; simp
  rw [← eq, ← sum_boole, mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

lemma slack_nonneg (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    0 ≤ slack I p S := by
  obtain ⟨Q,hQ,hb,hmarg⟩ := hp
  unfold slack
  rw [expected_card Q hmarg]
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ B, Q B * (rk I S : ℝ) := by
      refine sum_le_sum fun B _ => ?_
      by_cases h : Base I B
      · apply mul_le_mul_of_nonneg_left _ (hQ.1 B)
        exact_mod_cast rk_ge (inter_subset_left (s₂ := B) (s₁ := S))
          (hm.2.1 _ B inter_subset_right h.1)
      · simp [hb B h]
    _ = _ := by rw [← sum_mul, hQ.2, one_mul]

@[simp] lemma slack_empty (I : Subsets n → Prop) (p : Fin n → ℚ) : slack I p ∅ = 0 := by
  classical
  have hz : rk I ∅ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro A h
    simpa using card_le_card (mem_powerset.mp (mem_filter.mp h).1)
  simp [slack, hz]

lemma slack_full (hm : matroid I) (hp : Promised I p) : slack I p univ = 0 := by
  obtain ⟨Q,hQ,hb,hmarg⟩ := hp
  unfold slack
  rw [expected_card Q hmarg]
  apply sub_eq_zero.mpr
  calc
    _ = ∑ B, Q B * (rk I univ : ℝ) := by rw [← sum_mul, hQ.2, one_mul]
    _ = _ := by
      refine sum_congr rfl fun B _ => ?_
      by_cases h : Base I B
      · simp [(h.best hm).eq]
      · simp [hb B h]

end
end BasisSampling
