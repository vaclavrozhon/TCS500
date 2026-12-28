import Rank

/-! A permutation records the zero-based position of each element. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def pre (σ : Order n) (k : ℕ) : Subsets n := univ.filter (fun i => (σ i).val < k)

@[simp] lemma mem_pre {σ : Order n} {i : Fin n} {k : ℕ} : i ∈ pre σ k ↔ (σ i).val < k := by
  simp [pre]

@[simp] lemma pre_zero (σ : Order n) : pre σ 0 = ∅ := by ext; simp
@[simp] lemma pre_all (σ : Order n) : pre σ n = univ := by ext; simp

lemma pre_step (σ : Order n) (i : Fin n) :
    pre σ ((σ i).val + 1) = insert i (pre σ (σ i).val) := by
  ext j
  rw [mem_insert, mem_pre, mem_pre, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.val_inj,
    σ.injective.eq_iff]

def chosen (I : Subsets n → Prop) (σ : Order n) : Subsets n :=
  univ.filter fun i => rk I (pre σ (σ i).val) < rk I (pre σ ((σ i).val+1))

lemma mem_chosen (I : Subsets n → Prop) (σ : Order n) (i : Fin n) :
    i ∈ chosen I σ ↔ rk I (pre σ (σ i).val) < rk I (insert i (pre σ (σ i).val)) := by
  simp only [chosen, mem_filter, mem_univ, true_and, pre_step]

lemma greedy_best (hm : matroid I) (σ : Order n) (k : ℕ) (hk : k ≤ n) :
    Best I (pre σ k) (chosen I σ ∩ pre σ k) := by
  induction k with
  | zero =>
    rw [pre_zero, inter_empty]
    exact ⟨Subset.rfl,hm.1,fun B hb _ => card_le_card hb⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := σ.surjective ⟨k,hk⟩
    have e : (σ i).val = k := congrArg Fin.val hi
    have hs := pre_step σ i
    have ht := mem_chosen I σ i
    have ha : i ∉ pre σ k := by simp [e]
    have h := ih (by omega)
    rw [e] at hs ht
    rw [h.test hm i ha] at ht
    rw [hs]
    by_cases ok : i ∈ chosen I σ
    · rw [inter_insert_of_mem ok]
      exact h.augment hm i ha (ht.mp ok)
    · rw [inter_insert_of_notMem ok]
      exact h.skip hm i (mt ht.mpr ok)

lemma chosen_base (hm : matroid I) (σ : Order n) : Base I (chosen I σ) := by
  have h := greedy_best hm σ n le_rfl
  rw [pre_all,inter_univ] at h
  exact h.base

lemma greedy_test (hm : matroid I) (σ : Order n) (i : Fin n) :
    i ∈ chosen I σ ↔ I (insert i (chosen I σ ∩ pre σ (σ i).val)) :=
  (mem_chosen _ _ _).trans ((greedy_best hm σ _ (σ i).isLt.le).test hm i (by simp))

lemma increment (hm : matroid I) (p : Fin n → ℚ) (σ : Order n) (i : Fin n) :
    (if i ∈ chosen I σ then (1:ℝ) else 0) - (p i : ℝ) =
    slack I p (pre σ ((σ i).val+1)) - slack I p (pre σ (σ i).val) := by
  have h0 := greedy_best hm σ _ (σ i).isLt.le
  have h1 := greedy_best hm σ _ (show (σ i).val+1 ≤ n from (σ i).isLt)
  have hi : i ∉ pre σ (σ i).val := by simp
  unfold slack
  rw [h1.eq,h0.eq,pre_step,sum_insert hi]
  by_cases ok : i ∈ chosen I σ
  · rw [if_pos ok,inter_insert_of_mem ok,card_insert_of_notMem
       (show i ∉ chosen I σ ∩ pre σ (σ i).val from fun e => hi (mem_inter.mp e).2)]
    push_cast
    ring
  · rw [if_neg ok,inter_insert_of_notMem ok]
    ring

/-- If a later prefix accepts j, an earlier prefix of the same order will also
accept j, provided neither contains it. -/
lemma earlier (hm : matroid I) (σ : Order n) (j : Fin n) (hj : j ∈ chosen I σ)
    (k : ℕ) (hk : k ≤ (σ j).val) :
    rk I (pre σ k) < rk I (insert j (pre σ k)) := by
  rw [(greedy_best hm σ k (hk.trans (σ j).isLt.le)).test hm j (by simp [not_lt.mpr hk])]
  apply hm.2.1 _ _ _ ((greedy_test hm σ j).mp hj)
  apply insert_subset_insert
  intro i hi
  obtain ⟨ha,hb⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨ha, mem_pre.mpr (lt_of_lt_of_le (mem_pre.mp hb) hk)⟩

end
end BasisSampling
