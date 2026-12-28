import Definitions.Def_TCS500_C_Algorithms
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/- Exact sampling of matroid bases. The final theorem is solution. -/

-- Rank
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

-- Greedy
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

-- Exchange
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}

def stepOrder (i : Fin n) (r : Order n) (σ : Order n) : Order n :=
  σ.trans (Equiv.swap (σ i) (r (σ i)))

lemma step_at (i : Fin n) (r σ : Order n) : stepOrder i r σ i = r (σ i) := by
  simp [stepOrder]

lemma undo (i : Fin n) (r σ : Order n) : stepOrder i r.symm (stepOrder i r σ) = σ := by
  ext j
  unfold stepOrder
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.symm_apply_apply]
  rw [Equiv.swap_comm (r (σ i))]
  simp

def move (i : Fin n) : Equiv.Perm (Order n) :=
  ⟨stepOrder i (finRotate n),stepOrder i (finRotate n).symm,undo i _,undo i (finRotate n).symm⟩

lemma rot_val (i : Fin n) : (finRotate n i).val = (i.val+1) % n := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma later (i : Fin n) (σ : Order n) (h : (σ i).val+1 < n) :
    (move i σ i).val = (σ i).val+1 := by
  change (stepOrder _ _ _ _).val = _
  rw [step_at, rot_val, Nat.mod_eq_of_lt h]

lemma wrap (i : Fin n) (σ : Order n) (h : (σ i).val+1 = n) :
    (move i σ i).val = 0 := by
  change (stepOrder _ _ _ _).val = _
  rw [step_at, rot_val, h, Nat.mod_self]

lemma same_pre (i : Fin n) (σ : Order n) (h : (σ i).val+1 < n)
    (k : ℕ) (hk : k ≠ (σ i).val+1) : pre σ k = pre (move i σ) k := by
  have hr : (finRotate n (σ i)).val = (σ i).val+1 := by rw [rot_val,Nat.mod_eq_of_lt h]
  ext j
  rw [mem_pre,mem_pre]
  change _ ↔ (Equiv.swap (σ i) (finRotate n (σ i)) (σ j)).val < k
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; omega
  · rw [h2]; omega
  · rfl

lemma exchange (hm : matroid I) (i : Fin n) (σ : Order n) (h : (σ i).val+1 < n) :
    (chosen I σ).erase i ⊆ (chosen I (move i σ)).erase i := by
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  refine mem_erase.mpr ⟨hne,?_⟩
  have hr : (finRotate n (σ i)).val = (σ i).val+1 := by rw [rot_val,Nat.mod_eq_of_lt h]
  have hpos : move i σ j =
      if σ j = finRotate n (σ i) then σ i else σ j := by
    change Equiv.swap (σ i) (finRotate n (σ i)) (σ j) = _
    rw [Equiv.swap_apply_def, if_neg (σ.injective.ne hne)]
  rw [mem_chosen, hpos]
  split_ifs with e
  · rw [← same_pre _ _ h _ (by omega : (σ i).val ≠ (σ i).val+1)]
    apply earlier hm σ j hj
    rw [e,hr]
    omega
  · have hk : (σ j).val ≠ (σ i).val+1 := by rw [← hr]; exact mt Fin.ext e
    rw [← same_pre _ _ h _ hk]
    exact (mem_chosen _ _ _).mp hj

end
end BasisSampling

-- Weights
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

-- Regression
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

-- Clocks
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}
open AtlasA

abbrev Traces := (t : ℕ) → Cube t → Option Bits

def hit (X : Traces) (t : ℕ) (y : Bits) : ℝ :=
  avg fun u : Cube t => if X t u = some y then 1 else 0
def done (X : Traces) (t : ℕ) : ℝ :=
  avg fun u : Cube t => if (X t u).isSome then 1 else 0
def cost (X : Traces) (c : ℝ) : Prop :=
  ∀ t, (∑ j ∈ range t, (1 - done X j)) ≤ c

def prob (X : Traces) (S : Subsets n) : ℝ :=
  sSup {v : ℝ | ∃ t, v = hit X t (setBits S)}

def wordMass (Q : Subsets n → ℝ) (y : Bits) : ℝ :=
  ∑ S, if setBits S = y then Q S else 0

def Dominated (X : Traces) (Q : Subsets n → ℝ) :=
  ∀ t y, hit X t y ≤ wordMass Q y

lemma inject_bits : Function.Injective (setBits (n := n)) := by
  intro S T h
  have he := List.ofFn_injective h
  ext i
  have ht := congrFun he i
  simpa using ht

@[simp] lemma wordMass_set (Q : Subsets n → ℝ) (S : Subsets n) :
    wordMass Q (setBits S) = Q S := by
  simp [wordMass, inject_bits.eq_iff]

variable {X : Traces} {Q : Subsets n → ℝ} {c : ℝ}

lemma returns_positive {t : ℕ} {u : Cube t} {y : Bits} (h : X t u = some y) :
    0 < hit X t y := by
  unfold hit avg
  apply div_pos _ (by positivity)
  exact sum_pos' (fun i _ => by split <;> norm_num) ⟨u,mem_univ _,by rw [if_pos h]; norm_num⟩

lemma all_returns (hd : Dominated X Q) (hb : ∀ S, ¬ Base I S → Q S = 0)
    (t : ℕ) (u : Cube t) (y : Bits) (h : X t u = some y) : ∃ S, Base I S ∧ setBits S = y := by
  have hp := lt_of_lt_of_le (returns_positive h) (hd t y)
  by_contra he
  apply hp.ne'
  unfold wordMass
  refine sum_eq_zero fun S _ => ?_
  split_ifs with hs
  · exact hb _ (fun hS => he ⟨S,hS,hs⟩)
  · rfl

lemma done_sum (hd : Dominated X Q) (t : ℕ) :
    done X t = ∑ S : Subsets n, hit X t (setBits S) := by
  unfold done hit avg
  rw [← sum_div, sum_comm (s := (univ : Finset (Subsets n)))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  cases h : X t u with
  | none => simp [h]
  | some y =>
    have hp := lt_of_lt_of_le (returns_positive h) (hd t y)
    have he : ∃ S : Subsets n, setBits S = y := by
      by_contra! hne
      simp [wordMass,hne] at hp
    obtain ⟨S,rfl⟩ := he
    simp [h, inject_bits.eq_iff]

lemma no_positive_gap (hc : cost X c) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∀ t, ε ≤ 1 - done X t := by
  intro h
  obtain ⟨t,ht⟩ := exists_nat_gt (c/ε)
  have he : (∑ _j ∈ range t, ε) ≤ c := le_trans (sum_le_sum (fun j _ => h j)) (hc t)
  simp only [sum_const,card_range,nsmul_eq_mul] at he
  exact (not_lt_of_ge he) ((div_lt_iff₀ hε).mp ht)

theorem exact_clock (hc : cost X c) (hd : Dominated X Q) (hq : law Q) :
    (prob (n := n) X) = Q := by
  have upper : ∀ t (S : Subsets n), hit X t (setBits S) ≤ Q S :=
    fun t S => (hd t _).trans_eq (wordMass_set _ S)
  funext S
  have hb : ∀ x ∈ {v : ℝ | ∃ t, v = hit X t (setBits S)}, x ≤ Q S := by
    rintro x ⟨t,rfl⟩
    exact upper t S
  have hsup : prob X S ≤ Q S := csSup_le ⟨_,0,rfl⟩ hb
  refine le_antisymm hsup (le_of_not_gt fun h => ?_)
  apply no_positive_gap hc (Q S - prob X S) (sub_pos.mpr h)
  intro t
  have ht : hit X t (setBits S) ≤ prob X S := le_csSup ⟨_,hb⟩ ⟨t,rfl⟩
  rw [done_sum hd, ← hq.2, ← sum_sub_distrib]
  exact (sub_le_sub_left ht _).trans (single_le_sum
    (f := fun B => Q B - hit X t (setBits B))
    (fun B _ => sub_nonneg.mpr (upper t B)) (mem_univ S))

end
end BasisSampling

-- Machine
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}
open AtlasA

def encode (p : Fin n → ℚ) : Bits :=
  codeNat n ++ (List.ofFn fun i => ratBits (p i)).flatten

open scoped Classical in
def ask (I : Subsets n → Prop) (s : Bits) : Bool :=
  decide (∃ S, s = setBits S ∧ I S)

def runs (M : OracleTM) (I : Subsets n → Prop) (p : Fin n → ℚ) : Traces :=
  fun t r => oRun M (ask I) t r (oStart M (encode p))

/-- The outstanding implementation requirement. Its finite-time condition
is just an upper bound on the mass of each string. -/
def Implements (M : OracleTM) (a b : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
    matroid I → Promised I p →
    cost (runs M I p) (poly a b (n+(encode p).length)) ∧
    ∃ r, MaxChain I p r ∧ Dominated (runs M I p) (output I p r)

theorem reduce_to_machine {M : OracleTM} {a b : ℕ} (h : Implements M a b) :
    Atlas500.GroupC.TCS2861 := by
  classical
  refine ⟨M,a,b,?_⟩
  intro n hn I p hm
  dsimp only
  intro hp
  have hp' : Promised I p := hp
  obtain ⟨ht,r,hc,hd⟩ := h n hn I p hm hp'
  have he := exact_clock ht hd (output_law hm hp' hc)
  refine ⟨ht,all_returns hd (output_support hm p r),?_,?_⟩
  · change ∀ i, marg (prob (n := n) (runs M I p)) i = p i
    rw [he]
    exact marginals hm hp' hc
  · change WNR p (prob (runs M I p))
    rw [he]
    exact regression hm hp' hc
end
end BasisSampling

-- Correction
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

-- Cuts
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def mass (μ f : α → ℝ) : ℝ := ∑ i, μ i * f i
def tv (W : α → α → ℝ) (f : α → ℝ) : ℝ := ∑ i, ∑ j, W i j * |f i - f j|
def energy (W : α → α → ℝ) (f : α → ℝ) : ℝ := ∑ i, ∑ j, W i j * (f i - f j)^2

open scoped Classical in
def flag (S : Finset α) (i : α) : ℝ := if i ∈ S then 1 else 0

lemma mass_flag (μ : α → ℝ) (S : Finset α) : mass μ (flag S) = ∑ i ∈ S, μ i := by
  classical
  unfold mass
  simp [flag]

structure Flow (μ : α → ℝ) (W : α → α → ℝ) (φ : ℝ) : Prop where
  prob : law μ
  pos : ∀ i, 0 < μ i
  nn : ∀ i j, 0 ≤ W i j
  sym : ∀ i j, W i j = W j i
  row : ∀ i, ∑ j, W i j = μ i
  lower : 0 < φ
  upper : φ ≤ 1
  cut : ∀ S : Finset α, (∑ i ∈ S, μ i) ≤ 1/2 → 4*φ * (∑ i ∈ S, μ i) ≤ tv W (flag S)

lemma peel (h : Flow μ W φ) (S : Finset α) (hs : ∑ i ∈ S, μ i ≤ 1/2)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hsupp : ∀ i, 0 < f i → i ∈ S) :
    4*φ * mass μ f ≤ tv W f := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hz : ∀ i, f i = 0
    · simp [tv, mass, hz]
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    let A := univ.filter (fun j => 0 < f j)
    obtain ⟨a,ha,hmin⟩ := A.exists_min_image f ⟨i,mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_ne (hf i) (Ne.symm hi)⟩⟩
    have sub : A ⊆ S := fun j hj => hsupp j (mem_filter.mp hj).2
    have ha' : 0 < f a := (mem_filter.mp ha).2
    have hm : ∀ i, i ∉ A → f i = 0 := by
      intro i hi
      exact le_antisymm (le_of_not_gt fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩)) (hf i)
    let g := fun j => f j - f a * flag A j
    have hg : ∀ j, 0 ≤ g j := by
      intro j
      by_cases hj : j ∈ A
      · simpa [g,flag,hj] using hmin j hj
      · simp [g,flag,hj,hf]
    have hga : g a = 0 := by simp [g,flag,ha]
    have sub' : S.erase a ⊂ S := erase_ssubset (sub ha)
    have hmono : ∀ B : Finset α, B ⊆ S → ∑ i ∈ B, μ i ≤ 1/2 :=
      fun B hb => le_trans (sum_le_sum_of_subset_of_nonneg hb (fun j _ _ => h.prob.1 j)) hs
    have ind := ih _ sub' (hmono _ sub'.1) g hg (by
      intro j hj
      apply mem_erase.mpr
      have hj' : j ∈ A := by
        by_contra hn
        simp [g,hm j hn,flag,hn] at hj
      exact ⟨fun e => by rw [e,hga] at hj; exact (lt_irrefl _) hj,sub hj'⟩)
    have me : mass μ g = mass μ f - f a * mass μ (flag A) := by
      unfold mass
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [g]; ring
    have te : tv W g = tv W f - f a * tv W (flag A) := by
      unfold tv
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hj : j ∈ A <;> by_cases hk : k ∈ A
      · simp [g,flag,hj,hk]
      · simp [g,flag,hj,hk,hm k hk,abs_of_nonneg (hf j),
          abs_of_nonneg (sub_nonneg.mpr (hmin j hj))]; ring
      · simp [g,flag,hj,hk,hm j hj,abs_of_nonneg (hf k),
          abs_of_nonpos (sub_nonpos.mpr (hmin k hk))]; ring
      · simp [g,flag,hj,hk]
    rw [me,mass_flag,te] at ind
    nlinarith [mul_le_mul_of_nonneg_left (h.cut A (hmono A sub)) ha'.le]

lemma median (h : Flow μ W φ) (f : α → ℝ) :
    ∃ c : ℝ, (∑ i ∈ univ.filter (fun i => f i < c), μ i) ≤ 1/2 ∧
      (∑ i ∈ univ.filter (fun i => c < f i), μ i) ≤ 1/2 := by
  classical
  have hn : (univ : Finset α).Nonempty := by
    by_contra he
    have := h.prob.2
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at this
    norm_num at this
  let L := fun x => univ.filter (fun i => f i ≤ f x)
  let A := univ.filter (fun x => 1/2 ≤ ∑ i ∈ L x, μ i)
  obtain ⟨x,_,hx⟩ := univ.exists_max_image f hn
  have hu : L x = univ := by ext; simp [L,hx _ (mem_univ _)]
  have mx : x ∈ A := mem_filter.mpr ⟨mem_univ _,by rw [hu,h.prob.2]; norm_num⟩
  obtain ⟨y,hy,hmin⟩ := A.exists_min_image f ⟨x,mx⟩
  refine ⟨f y,?_,?_⟩
  · let B := univ.filter (fun i => f i < f y)
    by_cases he : B.Nonempty
    · obtain ⟨z,hz,hmax⟩ := B.exists_max_image f he
      have sub : B ⊆ L z := fun i hi => mem_filter.mpr ⟨mem_univ _,hmax i hi⟩
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => h.prob.1 i)) ?_
      exact le_of_not_gt fun hh => (not_lt_of_ge
        (hmin z (mem_filter.mpr ⟨mem_univ _,hh.le⟩))) (mem_filter.mp hz).2
    · change ∑ i ∈ B, μ i ≤ 1/2
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty]; norm_num
  · have hh : 1/2 ≤ ∑ i ∈ L y, μ i := (mem_filter.mp hy).2
    have eq := sum_filter_add_sum_filter_not univ (fun i => f i ≤ f y) μ
    simp only [not_le,h.prob.2] at eq
    unfold L at hh
    linarith

end
end BasisSampling.Walk

-- Gap
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def norm2 (μ f : α → ℝ) : ℝ := mass μ fun i => f i ^ 2

lemma left_marg (h : Flow μ W φ) (f : α → ℝ) :
    ∑ i, ∑ j, W i j * f i = mass μ f := by
  simp_rw [← sum_mul,h.row]; rfl

lemma right_marg (h : Flow μ W φ) (f : α → ℝ) :
    ∑ i, ∑ j, W i j * f j = mass μ f := by
  rw [sum_comm]
  refine Eq.trans ?_ (left_marg h f)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.sym]

lemma square_bound (a b r : ℝ) :
    r * |a^2-b^2| ≤ (a-b)^2 + (r^2/2)*(a^2+b^2) := by
  rw [show a^2-b^2=(a-b)*(a+b) by ring, abs_mul]
  nlinarith only [sq_nonneg (|a-b| - r/2*|a+b|),
    sq_abs (a-b),congrArg (fun x : ℝ => r^2*x) (sq_abs (a+b)),sq_nonneg (r*(a-b))]

lemma upper_tv (h : Flow μ W φ) (f : α → ℝ) (r : ℝ) :
    r * tv W (fun i => f i ^ 2) ≤ energy W f + r^2 * norm2 μ f := by
  have he : norm2 μ f + norm2 μ f = ∑ i, ∑ j, W i j * (f i ^2 + f j ^2) := by
    simp_rw [mul_add,sum_add_distrib]
    exact congrArg₂ (·+·) (left_marg h (fun i => f i ^2)).symm (right_marg h (fun i => f i ^2)).symm
  have he' : r^2 * norm2 μ f = (r^2/2)*(norm2 μ f + norm2 μ f) := by ring
  rw [he',he]
  unfold tv energy
  rw [mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  convert mul_le_mul_of_nonneg_left (square_bound (f i) (f j) r) (h.nn i j) using 1 <;> ring

lemma small_gap (h : Flow μ W φ) (f : α → ℝ) (S : Finset α)
    (hs : ∑ i ∈ S, μ i ≤ 1/2) (supp : ∀ i, 0 < (f i)^2 → i ∈ S) :
    4*φ^2*norm2 μ f ≤ energy W f := by
  have hl := peel h S hs (fun i => f i ^ 2) (fun _ => sq_nonneg _) supp
  change 4*φ*norm2 μ f ≤ _ at hl
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*φ by linarith [h.lower])
  linarith only [ht,upper_tv h f (2*φ)]

lemma max_pair (a b c : ℝ) :
    (max (a-c) 0-max (b-c) 0)^2 + (max (c-a) 0-max (c-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a c with h1|h1 <;> rcases le_total b c with h2|h2
  · rw [max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr h2),
      max_eq_left (sub_nonneg.mpr h1),max_eq_left (sub_nonneg.mpr h2)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr h1),max_eq_left (sub_nonneg.mpr h2),
      max_eq_left (sub_nonneg.mpr h1),max_eq_right (sub_nonpos.mpr h2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · rw [max_eq_left (sub_nonneg.mpr h1),max_eq_right (sub_nonpos.mpr h2),
      max_eq_right (sub_nonpos.mpr h1),max_eq_left (sub_nonneg.mpr h2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · rw [max_eq_left (sub_nonneg.mpr h1),max_eq_left (sub_nonneg.mpr h2),
      max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr h2)]
    exact le_of_eq (by ring)

theorem gap (h : Flow μ W φ) (f : α → ℝ) (hf : mass μ f = 0) :
    4*φ^2*norm2 μ f ≤ energy W f := by
  obtain ⟨c,hc1,hc2⟩ := median h f
  let l := fun i => max (c-f i) 0
  let u := fun i => max (f i-c) 0
  have hl := small_gap h l _ hc1 (by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_not_ge ?_⟩
    intro he
    simp [l,max_eq_right (sub_nonpos.mpr he)] at hi)
  have hu := small_gap h u _ hc2 (by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_not_ge ?_⟩
    intro he
    simp [u,max_eq_right (sub_nonpos.mpr he)] at hi)
  have hnorm : norm2 μ f + c^2 = norm2 μ u + norm2 μ l := by
    have hc : c^2 = c^2*(∑ i, μ i) - 2*c*mass μ f := by rw [h.prob.2,hf]; ring
    rw [hc]
    unfold norm2 mass
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [u,l]
    rcases le_total (f i) c with ha | ha
    · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr ha)]; ring
    · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr ha)]; ring
  have et : energy W u + energy W l ≤ energy W f := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (max_pair _ _ _) (h.nn i j)
  have hh : norm2 μ f ≤ norm2 μ u + norm2 μ l := by linarith [sq_nonneg c]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*φ^2)).trans
    (by rw [mul_add]; exact (add_le_add hu hl).trans et)
end
end BasisSampling.Walk

-- Mixing
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def stepLaw (μ : α → ℝ) (W : α → α → ℝ) (ν ξ : α → ℝ) : Prop :=
  ∀ i, ξ i = (ν i + ∑ j, W j i * (ν j / μ j)) / 2

def err (μ ν : α → ℝ) (i : α) := (ν i - μ i) / μ i

lemma err_id (h : Flow μ W φ) (ν : α → ℝ) (i : α) :
    μ i * err μ ν i = ν i - μ i := by
  rw [err, mul_div_cancel₀ _ (h.pos i).ne']

lemma err_zero (h : Flow μ W φ) {ν : α → ℝ} (hn : law ν) :
    mass μ (err μ ν) = 0 := by
  unfold mass
  simp_rw [err_id h,sum_sub_distrib,h.prob.2,hn.2,sub_self]

lemma start_bound (h : Flow μ W φ) {ν : α → ℝ} (hn : law ν) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ i, m ≤ μ i) : norm2 μ (err μ ν) ≤ 1 / m := by
  have e : ∑ i, (ν i / m - 2*ν i + μ i) = 1/m - 1 := by
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,hn.2,h.prob.2]; ring
  refine le_trans (b := ∑ i, (ν i / m - 2*ν i + μ i)) ?_ (by rw [e]; linarith)
  refine sum_le_sum fun i _ => ?_
  have hi := h.pos i
  have hw : ν i ≤ 1 := (single_le_sum (f := ν) (fun j _ => hn.1 j) (mem_univ i)).trans_eq hn.2
  have he : ν i ^ 2 / μ i ≤ ν i / m := by
    rw [div_le_div_iff₀ hi hm]
    calc
      _ ≤ ν i * m := mul_le_mul_of_nonneg_right (by nlinarith [hn.1 i]) hm.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin i) (hn.1 i)
  have he' : μ i * err μ ν i ^ 2 = ν i ^ 2 / μ i - 2*ν i + μ i := by
    unfold err
    field_simp
    ring
  dsimp only
  rw [he']
  linarith

lemma step_err (h : Flow μ W φ) {ν ξ : α → ℝ} (hs : stepLaw μ W ν ξ) (i : α) :
    μ i * err μ ξ i = ∑ j, W i j * ((err μ ν i + err μ ν j) / 2) := by
  rw [err_id h,hs]
  calc
    _ = (∑ j, W i j * (err μ ν i / 2)) +
        (∑ j, (W j i * (ν j / μ j) - W i j) / 2) := by
      rw [← sum_mul,← sum_div,sum_sub_distrib,h.row,mul_div_assoc',err_id h]
      ring
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have e : err μ ν j = ν j / μ j - 1 := by
        rw [err,sub_div,div_self (h.pos j).ne']
      rw [h.sym j i,e]
      ring

lemma one_step (h : Flow μ W φ) {ν ξ : α → ℝ} (hn : law ν) (hs : stepLaw μ W ν ξ) :
    norm2 μ (err μ ξ) ≤ (1-φ^2) * norm2 μ (err μ ν) := by
  let f := err μ ν
  let g := err μ ξ
  let a := fun i j => (f i+f j)/2
  have hs' : ∀ i, μ i * g i = ∑ j, W i j * a i j := step_err h hs
  have le : norm2 μ g ≤ ∑ i, ∑ j, W i j * a i j ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    have e : μ i * g i ^ 2 = ∑ j, W i j * (2*g i*a i j - (g i)^2) := by
      calc
        _ = 2*g i*(∑ j, W i j*a i j) - (∑ j, W i j) * (g i)^2 := by
          rw [← hs',h.row]; ring
        _ = _ := by
          rw [mul_sum,sum_mul,← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
    dsimp only
    rw [e]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (a i j-g i)]) (h.nn i j)
  have eq : (∑ i, ∑ j, W i j * a i j ^ 2) =
      (mass μ (fun i => f i ^ 2) + mass μ (fun i => f i ^ 2)) / 2 - energy W f / 4 := by
    rw [← left_marg h (fun i => f i ^ 2)]
    -- Replace just the second copy by the column sum.
    have ex := (left_marg h (fun i => f i ^ 2)).trans (right_marg h (fun i => f i^2)).symm
    conv_rhs => lhs; lhs; rhs; rw [ex]
    unfold energy
    rw [← sum_add_distrib, sum_div,sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div,sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by dsimp only [a]; ring
  change norm2 μ g ≤ (1-φ^2) * norm2 μ f
  rw [eq] at le
  have he : 4*φ^2*norm2 μ f ≤ energy W f := gap h f (err_zero h hn)
  change norm2 μ g ≤ (norm2 μ f + norm2 μ f)/2 - energy W f/4 at le
  linarith only [he,le]

theorem decay (h : Flow μ W φ) (ν : ℕ → α → ℝ) (hn : ∀ t, law (ν t))
    (hs : ∀ t, stepLaw μ W (ν t) (ν (t+1))) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ i, m ≤ μ i) (T : ℕ) :
    norm2 μ (err μ (ν T)) ≤ (1-φ^2)^T / m := by
  have hh : 0 ≤ 1-φ^2 := by nlinarith [h.upper,h.lower]
  induction T with
  | zero => rw [pow_zero]; exact start_bound h (hn 0) hm hmin
  | succ t ih =>
    rw [pow_succ',mul_div_assoc]
    exact (one_step h (hn t) (hs t)).trans (mul_le_mul_of_nonneg_left ih hh)

end
end BasisSampling.Walk

-- Precision
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def dyad (q : ℕ) : ℝ := 1 / 2^q

lemma dyad_pos (q : ℕ) : 0 < dyad q := by unfold dyad; positivity
lemma dyad_le (q : ℕ) : dyad q ≤ 1 := by
  unfold dyad
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

lemma precision_bound {B q T : ℕ} (h : Flow μ W φ)
    (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) :
    (1-φ^2)^T / dyad B ≤ dyad B * (dyad q)^2 := by
  have he : 0 ≤ 1-φ^2 := by nlinarith [h.upper,h.lower]
  have hi : (1-φ^2)^T ≤ Real.exp (-φ^2)^T :=
    pow_le_pow_left₀ he (by linarith [Real.add_one_le_exp (-(φ^2))]) _
  rw [← Real.exp_nat_mul] at hi
  have hd : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have aux (k : ℕ) : Real.exp (-(k:ℝ)) ≤ dyad k := by
    unfold dyad
    rw [Real.exp_neg, one_div,show (k:ℝ) = (k:ℝ)*1 by ring,Real.exp_nat_mul]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hd k)
  rw [div_le_iff₀ (dyad_pos B)]
  calc
    _ ≤ Real.exp (↑T * -(φ^2)) := hi
    _ ≤ Real.exp ((-(B:ℝ) + -(q:ℝ)) + (-(B:ℝ) + -(q:ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-(B:ℝ)) * Real.exp (-(q:ℝ)))^2 := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ (dyad B * dyad q)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (aux B) (aux q) (Real.exp_pos _).le (dyad_pos _).le) _
    _ = _ := by ring

/-- Starting with any distribution, T steps suffice for pointwise relative error. -/
theorem pointwise (h : Flow μ W φ) (ν : ℕ → α → ℝ) (hn : ∀ t, law (ν t))
    (hs : ∀ t, stepLaw μ W (ν t) (ν (t+1))) {B q T : ℕ}
    (hmin : ∀ i, dyad B ≤ μ i) (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) (i : α) :
    |ν T i - μ i| ≤ dyad q * μ i := by
  have he := (decay h ν hn hs (dyad_pos B) hmin T).trans (precision_bound h ht)
  apply relative_of_energy h.pos (dyad_pos q) hmin _ i
  apply le_trans _ he
  refine sum_le_sum fun j _ => le_of_eq ?_
  have hp := h.pos j
  dsimp only [err]
  field_simp

theorem perfect (h : Flow μ W φ) (ν : ℕ → α → ℝ) (hn : ∀ t, law (ν t))
    (hs : ∀ t, stepLaw μ W (ν t) (ν (t+1))) {B q T : ℕ}
    (hmin : ∀ i, dyad B ≤ μ i) (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) :
    law (residual μ (ν T) (dyad q)) ∧ ∀ i, (1-dyad q)*ν T i +
        dyad q * residual μ (ν T) (dyad q) i = μ i := by
  exact correct h.prob (hn T) (dyad_pos q) (dyad_le q)
    (fun i => (le_abs_self _).trans (pointwise h ν hn hs hmin ht i))

end
end BasisSampling.Walk

-- FiniteWalk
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

-- ClockStep
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

abbrev Oracle := Bits → Bool
variable {M : OracleTM}

def snapshot (s : OState M) := fun j => s.tape j (s.heads j)

def putPort (O : Oracle) (s : OState M) (op : Port) : OState M :=
  match op with
  | .wait => s
  | .emit b => {s with output := b :: s.output}
  | .queryBit b => {s with pending := b :: s.pending}
  | .submit => {s with pending := [],reply := O s.pending.reverse}

def tick (O : Oracle) (s : OState M) (b : Bool) : Option (OState M) :=
  match M.step s.q (snapshot s) s.reply b with
  | none => none
  | some (q,w,m,op) =>
    some (putPort O
      ⟨q, fun i => Function.update (s.tape i) (s.heads i) (w i),
       fun i => shift (s.heads i) (m i),s.pending,s.reply,s.output⟩ op)

def trace (O : Oracle) (s : OState M) : Traces := fun t r => oRun M O t r s

lemma run_tick (O : Oracle) (s : OState M) {t : ℕ} (u : Cube (t+1)) :
    trace O s (t+1) u = match tick O s (u 0) with
      | none => some s.output.reverse
      | some v => trace O v t (fun i => u i.succ) := by
  unfold trace tick snapshot
  rw [oRun]
  cases M.step s.q (fun j => s.tape j (s.heads j)) s.reply (u 0) with
  | none => rfl
  | some v => rcases v with ⟨q,w,m,op⟩; cases op <;> rfl

lemma avg_split {t : ℕ} (f : Cube (t+1) → ℝ) :
    avg f = (avg (fun r : Cube t => f (Fin.cons true r)) +
              avg (fun r : Cube t => f (Fin.cons false r))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  change ((∑ r : Cube t, f (Fin.cons true r)) +
    (∑ r : Cube t, f (Fin.cons false r))) / (2^t*2) = _
  rw [← add_div,div_div]

lemma avg_const (t : ℕ) (c : ℝ) : avg (fun _ : Cube t => c) = c := by
  simp [avg, Cube]

abbrev Test := Option Bits

def fee : Test → ℝ
  | none => 1
  | some _ => 0

def prize (w : Bits) : Test → ℝ
  | none => 0
  | some y => if w = y then 1 else 0

def val (O : Oracle) (s : OState M) (t : ℕ) : Test → ℝ
  | none => ∑ j ∈ range t, (1 - done (trace O s) j)
  | some y => hit (trace O s) t y

@[simp] lemma val_zero (O : Oracle) (s : OState M) (z : Test) : val O s 0 z = 0 := by
  cases z <;> simp [val,hit,trace,oRun,avg]

@[simp] lemma done_zero (O : Oracle) (s : OState M) : done (trace O s) 0 = 0 := by
  simp [done,trace,oRun,avg]

lemma val_step {O : Oracle} {s : OState M} {v : Bool → OState M}
    (h : ∀ b, tick O s b = some (v b)) (t : ℕ) (z : Test) :
    val O s (t+1) z = fee z + (val O (v true) t z + val O (v false) t z) / 2 := by
  have he (k : ℕ) (b : Bool) (u : Cube k) :
      trace O s (k+1) (Fin.cons b u) = trace O (v b) k u := by
    rw [run_tick]
    simp [h]
  cases z with
  | some y =>
    simp only [val,fee,zero_add,hit]
    rw [avg_split]
    simp only [he]
  | none =>
    have hd (k : ℕ) : done (trace O s) (k+1) =
        (done (trace O (v true)) k + done (trace O (v false)) k)/2 := by
      unfold done
      rw [avg_split]
      simp only [he]
    simp only [val,fee]
    rw [sum_range_succ',done_zero,sub_zero,add_comm,← sum_add_distrib,sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hd]; ring

lemma val_halt {O : Oracle} {s : OState M}
    (h : ∀ b, tick O s b = none) (t : ℕ) (z : Test) :
    val O s (t+1) z = fee z + prize s.output.reverse z := by
  have he (k : ℕ) (u : Cube (k+1)) : trace O s (k+1) u = some s.output.reverse := by
    rw [run_tick,h]
  cases z with
  | none =>
    simp only [val,fee,prize,sum_range_succ',done_zero]
    have hd (k : ℕ) : done (trace O s) (k+1) = 1 := by
      unfold done
      simp only [he,Option.isSome_some, ↓reduceIte,avg_const]
    simp [hd]
  | some y =>
    simp only [val,fee,prize,hit,he,Option.some.injEq,avg_const,zero_add]

lemma nonneg_fee (z : Test) : 0 ≤ fee z := by cases z <;> simp [fee]
lemma nonneg_prize (w : Bits) (z : Test) : 0 ≤ prize w z := by
  cases z with
  | none => exact le_rfl
  | some _ => simp [prize]; split <;> norm_num

end
end BasisSampling.Program

-- StackCode
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

inductive Edit where
  | keep
  | pop
  | push (b : Bool)
  deriving DecidableEq, Fintype

def edit : Edit → Bits → Bits
  | .keep, l => l
  | .pop, l => l.tail
  | .push b, l => b :: l

def dir : Edit → Motion
  | .keep => .stay
  | .pop => .right
  | .push _ => .left

def mark : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def peek (b : Fin 3) : Option Bool :=
  if b = 0 then none else some (b = 2)

@[simp] lemma peek_mark (o : Option Bool) : peek (mark o) = o := by
  rcases o with _|(_|_) <;> decide

def write : Edit → Fin 3 → Fin 3
  | .push b, _ => mark (some b)
  | _, a => a

def represents (t : ℤ → Fin 3) (z : ℤ) (l : Bits) : Prop :=
  ∀ k : ℕ, t (z + k) = mark l[k]?

lemma tape_top {t : ℤ → Fin 3} {z : ℤ} {l : Bits} (h : represents t z l) :
    peek (t z) = l.head? := by
  have e := h 0
  simp at e
  rw [e, peek_mark]
  cases l <;> rfl

lemma tape_update {t : ℤ → Fin 3} {z : ℤ} {l : Bits} (h : represents t z l) (d : Edit) :
    let a := shift z (dir d)
    represents (Function.update t a (write d (t a))) a (edit d l) := by
  intro a k
  cases d with
  | keep => simpa [a,dir,edit,write,shift] using h k
  | pop =>
    have e : z + 1 + (k:ℤ) = z + ((k+1:ℕ):ℤ) := by omega
    dsimp [a,dir,edit,write,shift]
    rw [Function.update_eq_self, e,h]
    cases l <;> simp
  | push b =>
    cases k with
    | zero => simp [a,dir,shift,write,edit]
    | succ k =>
      have e : z - 1 + ((k:ℤ)+1) = z + k := by omega
      dsimp [a,dir,shift,write,edit]
      rw [e,Function.update_of_ne (by omega : z+(k:ℤ) ≠ z-1),h]

abbrev Reg (k : ℕ) := Fin (k+1)
abbrev Stacks (k : ℕ) := Reg k → Bits
abbrev Action (k : ℕ) := Reg k → Edit
abbrev View (k : ℕ) := Reg k → Option Bool

structure Store (k : ℕ) where
  regs : Stacks k
  pending : Bits
  reply : Bool
  output : Bits

variable {k : ℕ}
def init (k : ℕ) (x : Bits) : Store k :=
  ⟨fun i => if i = 0 then x else [], [], false, []⟩

def ports (O : Oracle) (s : Store k) : Port → Store k
  | .wait => s
  | .emit b => {s with output := b :: s.output}
  | .queryBit b => {s with pending := b :: s.pending}
  | .submit => {s with pending := [],reply := O s.pending.reverse}

def update (O : Oracle) (s : Store k) (d : Action k) (op : Port) : Store k :=
  ports O {s with regs := fun i => edit (d i) (s.regs i)} op

def view (s : Store k) : View k := fun i => (s.regs i).head?

structure Controller (k : ℕ) (Q : Type) where
  start : Q
  step : Q → View k → Bool → Bool → Option (Q × Action k × Port)

abbrev Phase (k : ℕ) (Q : Type) := Q ⊕ (Q × Action k)
abbrev Labels (k : ℕ) (Q : Type) [Fintype Q] := Fin (Fintype.card (Phase k Q)+1)

variable {Q : Type} [Fintype Q]

def tag (s : Phase k Q) : Labels k Q := (Fintype.equivFin _ s).succ

def readTag (P : Controller k Q) (i : Labels k Q) : Phase k Q :=
  Fin.cases (.inl P.start) (fun j => (Fintype.equivFin _).symm j) i

@[simp] lemma tag_ok (P : Controller k Q) (s : Phase k Q) : readTag P (tag s) = s := by
  simp [readTag,tag]

def compile (P : Controller k Q) : OracleTM where
  states := Fintype.card (Phase k Q)
  tapes := k
  alphabet := 0
  step pc x reply b :=
    match readTag P pc with
    | .inl q =>
      match P.step q (fun i => peek (x i)) reply b with
      | none => none
      | some (r,d,op) => some (tag (.inr (r,d)), x,fun i => dir (d i),op)
    | .inr (r,d) =>
      some (tag (.inl r),fun i => write (d i) (x i),fun _ => .stay,.wait)

end
end BasisSampling.Program

-- StackRun
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q : Type} [Fintype Q] {P : Controller k Q}

structure Rel (P : Controller k Q) (s : OState (compile P)) (q : Q) (a : Store k) : Prop where
  pc : readTag P s.q = .inl q
  tapes : ∀ i : Reg k, represents (s.tape i) (s.heads i) (a.regs i)
  pending : s.pending = a.pending
  reply : s.reply = a.reply
  output : s.output = a.output

lemma initial (P : Controller k Q) (x : Bits) :
    Rel P (oStart (compile P) x) P.start (init k x) := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · rfl
  · intro i j
    by_cases hi : i = 0
    · subst i
      simp [oStart,init]
      cases x[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [oStart,init,hi,mark]
      rw [if_neg (fun h => hi h.1)]
      rfl

variable {s : OState (compile P)} {q : Q} {a : Store k}

lemma Rel.peek_eq (h : Rel P s q a) :
    (fun i => peek (snapshot s i)) = view a :=
  funext fun i => tape_top (h.tapes i)

lemma Rel.stop (h : Rel P s q a) (O : Oracle) (b : Bool)
    (e : P.step q (view a) a.reply b = none) :
    tick O s b = none := by
  unfold tick
  simp only [compile,h.pc,h.reply]
  rw [← h.peek_eq] at e
  erw [e]

def middle (s : OState (compile P)) (r : Q) (d : Action k) (v : Store k) :
    OState (compile P) :=
  ⟨tag (.inr (r,d)),s.tape,fun i => shift (s.heads i) (dir (d i)),
    v.pending,v.reply,v.output⟩

def finish (s : OState (compile P)) (r : Q) (d : Action k) : OState (compile P) :=
  ⟨tag (.inl r),fun i => Function.update (s.tape i) (s.heads i) (write (d i) (snapshot s i)),
    s.heads,s.pending,s.reply,s.output⟩

lemma Rel.advance (h : Rel P s q a) (O : Oracle) (b : Bool)
    {r : Q} {d : Action k} {op : Port}
    (e : P.step q (view a) a.reply b = some (r,d,op)) :
    tick O s b = some (middle s r d (update O a d op)) := by
  unfold tick
  simp only [compile,h.pc,h.reply]
  rw [← h.peek_eq] at e
  erw [e]
  cases op <;> simp [middle,update,ports,putPort,snapshot,h.pending,h.output] <;> rfl

lemma second (O : Oracle) (s : OState (compile P)) (r : Q) (d : Action k)
    (v : Store k) (b : Bool) :
    tick O (middle s r d v) b = some (finish (middle s r d v) r d) := by
  simp [tick,compile,middle,tag_ok,putPort,finish,shift,snapshot]

lemma Rel.next (h : Rel P s q a) (O : Oracle) (r : Q) (d : Action k) (op : Port) :
    let v := update O a d op
    Rel P (finish (middle s r d v) r d) r v := by
  intro v
  refine ⟨tag_ok _ _,?_,rfl,rfl,rfl⟩
  intro i
  cases op <;> exact tape_update (h.tapes i) (d i)

end
end BasisSampling.Program

-- Budget
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q : Type} [Fintype Q] {P : Controller k Q} {z : Test} {O : Oracle}

abbrev Account (k : ℕ) (Q : Type) := Q → Store k → ℝ → Prop

inductive Charge (P : Controller k Q) (O : Oracle) (z : Test)
    (J : Account k Q) (q : Q) (a : Store k) (c : ℝ) : Prop
  | halt (stop : ∀ b, P.step q (view a) a.reply b = none)
      (paid : fee z + prize a.output.reverse z ≤ c)
  | step (r : Bool → Q) (d : Bool → Action k) (op : Bool → Port) (v : Bool → ℝ)
      (advance : ∀ b, P.step q (view a) a.reply b = some (r b,d b,op b))
      (post : ∀ b, J (r b) (update O a (d b) (op b)) (v b))
      (paid : 2 * fee z + (v true + v false) / 2 ≤ c)

def Valid (P : Controller k Q) (O : Oracle) (z : Test) (J : Account k Q) : Prop :=
  ∀ q a c, J q a c → 0 ≤ c ∧ Charge P O z J q a c

lemma fee_nonneg (z : Test) : 0 ≤ fee z := by cases z <;> simp [fee]

theorem clock_le {J : Account k Q} (h : Valid P O z J) (t : ℕ)
    {s : OState (compile P)} {q : Q} {a : Store k} {c : ℝ}
    (hs : Rel P s q a) (hj : J q a c) :
    val O s t z ≤ c := by
  induction t using Nat.strong_induction_on generalizing s q a c with
  | h t ih =>
    obtain ⟨hc,chg⟩ := h q a c hj
    cases t with
    | zero => simpa only [val_zero] using hc
    | succ t =>
      cases chg with
      | halt stop paid =>
        rw [val_halt (fun b => hs.stop O b (stop b)),hs.output]
        exact paid
      | step r d op v adv post paid =>
        let w b := update O a (d b) (op b)
        let m b := middle s (r b) (d b) (w b)
        have hm : ∀ b, tick O s b = some (m b) := fun b => hs.advance O b (adv b)
        have ht (b : Bool) : val O (m b) t z ≤ fee z + v b := by
          cases t with
          | zero =>
            rw [val_zero]
            exact add_nonneg (fee_nonneg z) (h _ _ _ (post b)).1
          | succ t =>
            let u := finish (m b) (r b) (d b)
            have hu : ∀ b', tick O (m b) b' = some u := second O s (r b) (d b) (w b)
            rw [val_step hu,add_self_div_two]
            exact add_le_add_right
              (ih t (by omega) (hs.next O (r b) (d b) (op b)) (post b)) _
        rw [val_step hm]
        linarith only [ht true,ht false,paid]

def Budget (P : Controller k Q) (O : Oracle) (z : Test) (q : Q) (a : Store k) (c : ℝ) :=
  ∃ J : Account k Q, Valid P O z J ∧ J q a c

def target {n : ℕ} (price : ℝ) (law : Subsets n → ℝ) : Test → ℝ
  | none => price
  | some y => wordMass law y

theorem compile_correct {x : Bits} {n : ℕ} {price : ℝ} {dist : Subsets n → ℝ}
    (h : ∀ z, Budget P O z P.start (init k x) (target price dist z)) :
    let X := trace O (oStart (compile P) x)
    cost X price ∧ Dominated X dist := by
  constructor
  · intro t
    obtain ⟨J,g,hg⟩ := h none
    exact clock_le g t (initial P x) hg
  · intro t y
    obtain ⟨J,g,hg⟩ := h (some y)
    exact clock_le g t (initial P x) hg

theorem reduce_to_controller (P : Controller k Q) (a b : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
      matroid I → Promised I p →
      ∃ r, MaxChain I p r ∧ ∀ z, Budget P (ask I) z P.start (init k (encode p))
        (target (poly a b (n+(encode p).length)) (output I p r) z)) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_machine (M := compile P) (a := a) (b := b)
  intro n hn I p hm hp
  obtain ⟨r,hr,hb⟩ := h n hn I p hm hp
  obtain ⟨ht,hd⟩ := compile_correct hb
  exact ⟨ht,r,hr,hd⟩

end
end BasisSampling.Program

-- Flow
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q R : Type} {z : Test} {O : Oracle}

abbrev Entry (k : ℕ) := Store k → ℝ → Prop
abbrev Move (k : ℕ) (Q : Type) := Q × Action k × Port
abbrev Instr (k : ℕ) (Q : Type) := View k → Bool → Bool → Move k Q

structure Block (k : ℕ) (Q : Type) where
  start : Q
  step : Q → Instr k (Option Q)

def jump (f : Q → R) (u : Move k Q) : Move k R := (f u.1, u.2)

def after (O : Oracle) (a : Store k) (J : Account k Q) (u : Move k Q) : ℝ → Prop :=
  J u.1 (update O a u.2.1 u.2.2)

def Pay (O : Oracle) (z : Test) (J : Account k Q) (u : Instr k Q) : Entry k :=
  fun a c => 0 ≤ c ∧ ∃ v : Bool → ℝ,
    (∀ b, after O a J (u (view a) a.reply b) (v b)) ∧
    2 * fee z + (v true + v false) / 2 ≤ c

def wire (f : Q → R) (u : Instr k Q) : Instr k R := fun x y b => jump f (u x y b)

lemma Pay.wire {J : Account k Q} {K : Account k R} {u : Instr k Q} {a : Store k}
    {c : ℝ} (h : Pay O z J u a c) (f : Q → R)
    (g : ∀ q a c, J q a c → K (f q) a c) : Pay O z K (Program.wire f u) a c := by
  obtain ⟨hn,v,hv,hp⟩ := h
  exact ⟨hn,v,fun b => g _ _ _ (hv b),hp⟩

def exitTo (J : Account k Q) (B : Entry k) : Account k (Option Q)
  | none => B
  | some q => J q

def Flow (P : Block k Q) (O : Oracle) (z : Test) (A B : Entry k) : Prop :=
  ∃ J : Account k Q,
    (∀ a c, A a c → J P.start a c) ∧
    ∀ q a c, J q a c → Pay O z (exitTo J B) (P.step q) a c

variable {P : Block k Q} {A B C : Entry k}

def haltAt (z : Test) : Entry k := fun a c => fee z + prize a.output.reverse z ≤ c

def close (P : Block k Q) : Controller k (Option Q) where
  start := some P.start
  step q x y b := q.map fun i => P.step i x y b

lemma prize_nonneg (w : Bits) (z : Test) : 0 ≤ prize w z := by
  cases z with
  | none => exact le_rfl
  | some y => simp [prize]; split <;> norm_num

theorem Flow.close [Fintype Q] (h : Flow P O z A (haltAt z))
    {a : Store k} {c : ℝ} (h₀ : A a c) :
    Budget (Program.close P) O z (some P.start) a c := by
  obtain ⟨J,g,hJ⟩ := h
  refine ⟨exitTo J (haltAt z),?_,g a c h₀⟩
  intro q w t hw
  cases q with
  | none =>
    have ht : fee z + prize w.output.reverse z ≤ t := hw
    exact ⟨le_trans (add_nonneg (fee_nonneg z) (prize_nonneg _ z)) ht,
      .halt (fun _ => rfl) ht⟩
  | some q =>
    obtain ⟨hn,v,hv,hp⟩ := hJ q w t hw
    let u b := P.step q (view w) w.reply b
    exact ⟨hn,.step (fun b => (u b).1) (fun b => (u b).2.1) (fun b => (u b).2.2)
      v (fun _ => rfl) hv hp⟩

theorem Flow.weaken {D : Entry k} (h : Flow P O z A B)
    (hin : ∀ a c, C a c → A a c) (hout : ∀ a c, B a c → D a c) : Flow P O z C D := by
  obtain ⟨J,g,hJ⟩ := h
  refine ⟨J,fun a c hc => g a c (hin a c hc),?_⟩
  intro q a c hj
  obtain ⟨hn,v,hv,hp⟩ := hJ q a c hj
  refine ⟨hn,v,?_,hp⟩
  intro b
  specialize hv b
  unfold after at hv ⊢
  cases he : (P.step q (view a) a.reply b).1 <;> rw [he] at hv
  · exact hout _ _ hv
  · exact hv

def seqBlock (P : Block k Q) (T : Block k R) : Block k (Q ⊕ R) where
  start := .inl P.start
  step
    | .inl q => wire (fun s => some (Option.elim s (.inr T.start) Sum.inl)) (P.step q)
    | .inr r => wire (Option.map Sum.inr) (T.step r)

theorem Flow.seq {T : Block k R} (h : Flow P O z A B) (h' : Flow T O z B C) :
    Flow (seqBlock P T) O z A C := by
  obtain ⟨J,g,hJ⟩ := h
  obtain ⟨K,f,hK⟩ := h'
  refine ⟨Sum.elim J K,g,?_⟩
  rintro (q|r) a c hj
  · apply (hJ q a c hj).wire
    rintro (_|q') w t hw
    · exact f w t hw
    · exact hw
  · apply (hK r a c hj).wire
    rintro (_|r') w t hw <;> exact hw

end
end BasisSampling.Program

-- Control
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q R : Type} {z : Test} {O : Oracle} {A B C : Entry k}

abbrev Guard (k : ℕ) := View k → Bool → Bool → Bool
abbrev Atomic (k : ℕ) := View k → Bool → Bool → Action k × Port

def idle (k : ℕ) : Action k := fun _ => .keep

@[simp] lemma update_idle (O : Oracle) (a : Store k) : update O a (idle k) .wait = a := rfl

def atom (u : Atomic k) : Block k Unit :=
  ⟨(), fun _ x y b => (none,u x y b)⟩

lemma atom_rule (u : Atomic k) (h : ∀ a c, A a c → 0 ≤ c ∧ ∃ v : Bool → ℝ,
    (∀ b, let p := u (view a) a.reply b
          B (update O a p.1 p.2) (v b)) ∧ 2 * fee z + (v true + v false) / 2 ≤ c) :
    Flow (atom u) O z A B := ⟨fun _ => A,fun _ _ h => h,fun _ => h⟩

def loop (g : Guard k) (P : Block k Q) : Block k (Option Q) where
  start := none
  step
    | none => fun x y b => (if g x y b then some (some P.start) else none,idle k,.wait)
    | some q => wire some (P.step q)

theorem loop_rule {g : Guard k} {P : Block k Q}
    (h : Flow P O z B A)
    (test : ∀ a c, A a c → 0 ≤ c ∧ ∃ v : Bool → ℝ,
      (∀ b, if g (view a) a.reply b then B a (v b) else C a (v b)) ∧
        2 * fee z + (v true + v false) / 2 ≤ c) :
    Flow (loop g P) O z A C := by
  obtain ⟨J,f,hJ⟩ := h
  refine ⟨exitTo J A,fun _ _ h => h,?_⟩
  rintro (_|q) a c ha
  · obtain ⟨hn,v,hv,hp⟩ := test a c ha
    refine ⟨hn,v,?_,hp⟩
    intro b
    specialize hv b
    change exitTo (exitTo J A) C (if g (view a) a.reply b then some (some P.start) else none)
      a (v b)
    cases e₀ : g (view a) a.reply b <;> simp only [e₀, Bool.false_eq_true, if_false, if_true] at hv ⊢
    · exact hv
    · exact f a _ hv
  · apply (hJ q a c ha).wire
    rintro (_|r) w t hw <;> exact hw

def branch (g : Guard k) (P : Block k Q) (T : Block k R) : Block k (Option (Q ⊕ R)) where
  start := none
  step
    | none => fun x y b =>
      (some (some (if g x y b then Sum.inl P.start else Sum.inr T.start)),idle k,.wait)
    | some (.inl q) => wire (Option.map (some ∘ Sum.inl)) (P.step q)
    | some (.inr r) => wire (Option.map (some ∘ Sum.inr)) (T.step r)

theorem branch_rule {g : Guard k} {P : Block k Q} {T : Block k R} {D : Entry k}
    (h : Flow P O z B D) (h' : Flow T O z C D)
    (test : ∀ a c, A a c → 0 ≤ c ∧ ∃ v : Bool → ℝ,
      (∀ b, if g (view a) a.reply b then B a (v b) else C a (v b)) ∧
        2 * fee z + (v true + v false) / 2 ≤ c) :
    Flow (branch g P T) O z A D := by
  obtain ⟨J,f,hJ⟩ := h
  obtain ⟨K,e,hK⟩ := h'
  refine ⟨exitTo (Sum.elim J K) A,fun _ _ h => h,?_⟩
  rintro (_|q|r) a c ha
  · obtain ⟨hn,v,hv,hp⟩ := test a c ha
    refine ⟨hn,v,?_,hp⟩
    intro b
    specialize hv b
    change Sum.elim J K (if g (view a) a.reply b then .inl P.start else .inr T.start) a (v b)
    cases e₀ : g (view a) a.reply b <;> simp only [e₀, Bool.false_eq_true, if_false, if_true] at hv ⊢
    · exact e _ _ hv
    · exact f _ _ hv
  · apply (hJ q a c ha).wire
    rintro (_|q') w t hw <;> exact hw
  · apply (hK r a c ha).wire
    rintro (_|r') w t hw <;> exact hw

end
end BasisSampling.Program

-- Deterministic
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q R : Type} {z : Test} {O : Oracle}
  {P : Block k Q} {T : Block k R} {A B C : Entry k}

def point (a : Store k) (t : ℝ) : Entry k := fun b u => a = b ∧ t = u

lemma Flow.collect (h : ∀ a c, A a c → Flow P O z (point a c) B) : Flow P O z A B := by
  let Good (J : Account k Q) := ∀ q a c, J q a c → Pay O z (exitTo J B) (P.step q) a c
  let K : Account k Q := fun q a c => ∃ J : Account k Q, Good J ∧ J q a c
  refine ⟨K,?_,?_⟩
  · intro a c ha
    obtain ⟨J,g,hJ⟩ := h a c ha
    exact ⟨J,hJ,g a c ⟨rfl,rfl⟩⟩
  · rintro q a c ⟨J,hJ,hj⟩
    obtain ⟨hn,v,hv,hp⟩ := hJ q a c hj
    refine ⟨hn,v,?_,hp⟩
    intro b
    specialize hv b
    unfold after at hv ⊢
    cases he : (P.step q (view a) a.reply b).1 <;> rw [he] at hv
    · exact hv
    · exact ⟨J,hJ,hv⟩

lemma Flow.atPoint {a : Store k} {t : ℝ} (h : Flow P O z A B) (ha : A a t) :
    Flow P O z (point a t) B := by
  refine h.weaken ?_ (fun _ _ h => h)
  rintro _ _ ⟨rfl,rfl⟩
  exact ha

def Exec (P : Block k Q) (O : Oracle) (a b : Store k) (t : ℕ) :=
  ∀ (z : Test) (c : ℝ), 0 ≤ c →
    Flow P O z (point a (2 * t * fee z + c)) (point b c)

variable {a b d : Store k} {t u : ℕ}

lemma Exec.then_do (h : Exec P O a b t) (h' : Exec T O b d u) :
    Exec (seqBlock P T) O a d (t+u) := by
  intro z c hc
  have hn := fee_nonneg z
  rw [show 2 * ((↑(t+u) : ℝ)) * fee z + c =
      2 * t * fee z + (2 * u * fee z + c) by push_cast; ring]
  exact (h z _ (by positivity)).seq (h' z c hc)

lemma Exec.post (h : Exec P O a b t) {c : ℝ} (hc : 0 ≤ c) (hb : B b c) :
    Flow P O z (point a (2 * t * fee z + c)) B := by
  refine (h z c hc).weaken (fun _ _ h => h) ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact hb

lemma exec_atom {v : Atomic k}
    (h : ∀ r, let f := v (view a) a.reply r
              update O a f.1 f.2 = b) : Exec (atom v) O a b 1 := by
  intro z c hc
  apply atom_rule
  rintro _ _ ⟨rfl,rfl⟩
  have hn := fee_nonneg z
  exact ⟨by positivity,fun _ => c, fun r => ⟨(h r).symm,rfl⟩,by simp⟩

lemma exec_branch_left {g : Guard k} (hg : ∀ r, g (view a) a.reply r = true)
    (h : Exec P O a b t) : Exec (branch g P T) O a b (t+1) := by
  intro z c hc
  have empty : Flow T O z (fun _ _ => False) (point b c) :=
    ⟨fun _ _ _ => False,fun _ _ h => h,fun _ _ _ h => h.elim⟩
  apply branch_rule (h z c hc) empty
  rintro _ _ ⟨rfl,rfl⟩
  have hn := fee_nonneg z
  refine ⟨by positivity,fun _ => 2 * t * fee z + c,?_,?_⟩
  · intro r
    rw [hg,if_pos rfl]
    exact ⟨rfl,rfl⟩
  · push_cast
    exact le_of_eq (by ring)

lemma exec_branch_right {g : Guard k} (hg : ∀ r, g (view a) a.reply r = false)
    (h : Exec T O a b t) : Exec (branch g P T) O a b (t+1) := by
  intro z c hc
  have empty : Flow P O z (fun _ _ => False) (point b c) :=
    ⟨fun _ _ _ => False,fun _ _ h => h,fun _ _ _ h => h.elim⟩
  apply branch_rule empty (h z c hc)
  rintro _ _ ⟨rfl,rfl⟩
  have hn := fee_nonneg z
  refine ⟨by positivity,fun _ => 2 * t * fee z + c,?_,?_⟩
  · intro r
    rw [hg,if_neg (by decide : false ≠ true)]
    exact ⟨rfl,rfl⟩
  · push_cast
    exact le_of_eq (by ring)

inductive Iter (g : Guard k) (P : Block k Q) (O : Oracle) : Store k → Store k → ℕ → Prop
  | stop {a : Store k} (h : ∀ r, g (view a) a.reply r = false) : Iter g P O a a 1
  | step {a b d : Store k} {t u : ℕ} (hg : ∀ r, g (view a) a.reply r = true) (h : Exec P O a b t)
      (rest : Iter g P O b d u) : Iter g P O a d (t+u+1)

lemma Iter.exec {g : Guard k} (h : Iter g P O a d t) : Exec (loop g P) O a d t := by
  intro z c hc
  let cost (n : ℕ) := 2 * (n:ℝ) * fee z + c
  have hn := fee_nonneg z
  have hpos (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity
  let A : Entry k := fun a t => ∃ u, Iter g P O a d u ∧ cost u = t
  let B : Entry k := fun a t => ∃ v u b, Exec P O a b v ∧ Iter g P O b d u ∧ cost (v+u) = t
  have hb : Flow P O z B A := by
    apply Flow.collect
    rintro a _ ⟨v,u,b,hv,hu,rfl⟩
    rw [show cost (v+u) = 2 * v * fee z + cost u by unfold cost; push_cast; ring]
    exact hv.post (hpos u) ⟨u,hu,rfl⟩
  have ht : Flow (loop g P) O z A (point d c) := by
    apply loop_rule hb
    rintro a _ ⟨n,hiter,rfl⟩
    refine ⟨hpos n,?_⟩
    cases hiter with
    | stop e =>
      refine ⟨fun _ => c,?_,?_⟩
      · intro r
        rw [e,if_neg (by decide : false ≠ true)]
        exact ⟨rfl,rfl⟩
      · simp [cost]
    | @step a b _ i j e hv hu =>
      refine ⟨fun _ => cost (i+j),?_,?_⟩
      · intro r
        rw [e,if_pos rfl]
        exact ⟨i,j,b,hv,hu,rfl⟩
      · unfold cost
        push_cast
        exact le_of_eq (by ring)
  exact ht.atPoint ⟨t,h,rfl⟩

end
end BasisSampling.Program

-- GreedyPass
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pass

def four (x y u v p : Bits) (b : Bool) (out : Bits := []) : Store 3 :=
  ⟨![x,y,u,v],p,b,out⟩

def takeOr (x y : Bits) : Bits := List.zipWith (· || ·) x y
def nonempty (i : Reg 3) : Guard 3 := fun x _ _ => (x i).isSome
def scanOne : Atomic 3 := fun x _ _ =>
  let b := (x 1).getD false
  let c := (x 0).getD false || b
  (![.pop,.pop,.push b,.push c], .queryBit c)

def scan := loop (nonempty 1) (atom scanOne)
def submit := atom (k := 3) (fun _ _ _ => (idle 3,.submit))
def putBack : Atomic 3 := fun x yes _ =>
  (![.keep,.push ((if yes then x 3 else x 2).getD false),.pop,.pop],.wait)
def restore := loop (nonempty 2) (atom putBack)
def round := seqBlock scan (seqBlock submit restore)
def passes := loop (nonempty 0) round

def sendBit : Atomic 3 := fun x _ _ =>
  (![.keep,.pop,.keep,.keep],.emit ((x 1).getD false))
def send := loop (nonempty 1) (atom sendBit)
def greedy := seqBlock passes send

lemma store_eq {s t : Store 3} (h : ∀ i, s.regs i = t.regs i)
    (hp : s.pending = t.pending) (hr : s.reply = t.reply) (ho : s.output = t.output) :
    s = t := by
  cases s; cases t; congr; exact funext h

variable (O : Oracle)

lemma scan_one (i j : Bool) (x y u v p : Bits) (b : Bool) :
    Exec (atom scanOne) O (four (i::x) (j::y) u v p b)
      (four x y (j::u) ((i || j)::v) ((i || j)::p) b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro l; fin_cases l <;> rfl

lemma scan_all (x y : Bits) (h : x.length = y.length) (tail u v p : Bits) (b : Bool) :
    Iter (nonempty 1) (atom scanOne) O (four (x++tail) y u v p b)
      (four tail [] (y.reverse++u) ((takeOr x y).reverse++v)
        ((takeOr x y).reverse++p) b) (2*y.length+1) := by
  induction y generalizing x u v p with
  | nil =>
    cases x with
    | nil => exact .stop (fun _ => rfl)
    | cons => simp at h
  | cons j y ih =>
    cases x with
    | nil => simp at h
    | cons i x =>
      have h' := ih x (by simpa using h) (j::u) ((i||j)::v) ((i||j)::p)
      have s := Iter.step (g := nonempty 1) (fun _ => rfl)
        (scan_one O i j (x++tail) y u v p b) h'
      simpa [takeOr,show 1+(2*y.length+1)+1 = 2*(y.length+1)+1 by omega] using s

lemma ask_row (x u v w : Bits) (b : Bool) :
    Exec submit O (four x [] u v w.reverse b) (four x [] u v [] (O w)) 1 := by
  apply exec_atom
  intro r
  simp [four,update,ports,idle,edit]

lemma restore_one (i j : Bool) (x y u v : Bits) (b : Bool) :
    Exec (atom putBack) O (four x y (i::u) (j::v) [] b)
      (four x ((if b then j else i)::y) u v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro l; fin_cases l <;> cases b <;> rfl

lemma restore_all (u v : Bits) (h : u.length = v.length) (x y : Bits) (b : Bool) :
    Iter (nonempty 2) (atom putBack) O (four x y u v [] b)
      (four x ((if b then v else u).reverse++y) [] [] [] b) (2*u.length+1) := by
  induction u generalizing v y with
  | nil =>
    cases v with
    | nil => cases b <;> exact .stop (fun _ => rfl)
    | cons => simp at h
  | cons i u ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      have h' := ih v (by simpa using h) ((if b then j else i)::y)
      have s := Iter.step (g := nonempty 2) (fun _ => rfl)
        (restore_one O i j x y u v b) h'
      cases b <;> simpa [show 1+(2*u.length+1)+1 = 2*(u.length+1)+1 by omega] using s

lemma process (x y : Bits) (h : x.length = y.length) (tail : Bits) (b : Bool) :
    let w := takeOr x y
    Exec round O (four (x++tail) y [] [] [] b)
      (four tail (if O w then w else y) [] [] [] (O w)) (4*y.length + 3) := by
  intro w
  have hw : w.length = y.length := by simp [w,takeOr,h]
  have s := (scan_all O x y h tail [] [] [] b).exec
  simp only [List.append_nil] at s
  have t := (restore_all O y.reverse w.reverse (by simp [hw]) tail [] (O w)).exec
  have e : (if O w then w.reverse else y.reverse).reverse = if O w then w else y := by
    split <;> simp
  rw [e,List.append_nil,List.length_reverse] at t
  rw [show 4*y.length+3 = (2*y.length+1) + (1 + (2*y.length+1)) by omega]
  exact s.then_do ((ask_row O tail y.reverse w.reverse w b).then_do t)

lemma send_all (x out : Bits) (b : Bool) :
    Iter (nonempty 1) (atom sendBit) O (four [] x [] [] [] b out)
      (four [] [] [] [] [] b (x.reverse++out)) (2*x.length+1) := by
  induction x generalizing out with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have e : Exec (atom sendBit) O (four [] (i::x) [] [] [] b out)
        (four [] x [] [] [] b (i::out)) 1 := by
      apply exec_atom
      intro r
      refine store_eq ?_ rfl rfl rfl
      intro l; fin_cases l <;> rfl
    have s := Iter.step (g := nonempty 1) (fun _ => rfl) e (ih (i::out))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using s

end Pass
end
end BasisSampling.Program

-- OracleGreedy
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pass

variable {n : ℕ} {I : Subsets n → Prop}

@[simp] lemma size (S : Subsets n) : (setBits S).length = n := by simp [setBits]

lemma takeOr_insert (i : Fin n) (S : Subsets n) :
    takeOr (setBits {i}) (setBits S) = setBits (insert i S) := by
  apply List.ext_getElem
  · simp [takeOr]
  · intro j h h'
    simp [takeOr,setBits]

open scoped Classical in
lemma ask_set (I : Subsets n → Prop) (S : Subsets n) :
    ask I (setBits S) = decide (I S) := by
  simp [ask,inject_bits.eq_iff]

def masks (σ : Order n) (k : ℕ) : ℕ → Bits
  | 0 => []
  | l+1 => if h : k < n then
      setBits {σ.symm ⟨k,h⟩} ++ masks σ (k+1) l else []

lemma length_masks (σ : Order n) {k l : ℕ} (h : k+l ≤ n) :
    (masks σ k l).length = l*n := by
  induction l generalizing k with
  | zero => simp [masks]
  | succ l ih =>
    rw [masks,dif_pos (by omega),List.length_append,size,ih (by omega),Nat.succ_mul,add_comm]

def acc (I : Subsets n → Prop) (σ : Order n) (k : ℕ) := chosen I σ ∩ pre σ k

lemma accept (hm : matroid I) (σ : Order n) (i : Fin n) :
    let k := (σ i).val
    let B := acc I σ k
    (if ask I (setBits (insert i B)) then setBits (insert i B) else setBits B) =
      setBits (acc I σ (k+1)) := by
  classical
  dsimp only [acc]
  simp only [ask_set,decide_eq_true_eq,←greedy_test hm,pre_step]
  by_cases h : i ∈ chosen I σ
  · rw [if_pos h,inter_insert_of_mem h]
  · rw [if_neg h,inter_insert_of_notMem h]

lemma run_row (hm : matroid I) (σ : Order n) {k : ℕ} (hk : k < n) (tail : Bits) (b : Bool) :
    ∃ c, Exec round (ask I)
        (four (setBits {σ.symm ⟨k,hk⟩} ++ tail) (setBits (acc I σ k)) [] [] [] b)
        (four tail (setBits (acc I σ (k+1))) [] [] [] c) (4*n+3) := by
  let i := σ.symm ⟨k,hk⟩
  have h := process (ask I) (setBits {i}) (setBits (acc I σ k)) (by simp) tail b
  have e := accept hm σ i
  have hi : (σ i).val = k := by simp [i]
  dsimp only at h e
  rw [hi] at e
  rw [takeOr_insert,e,size] at h
  exact ⟨_,h⟩

lemma all_rows (hm : matroid I) (σ : Order n) {k l : ℕ} (h : k+l = n)
    (b : Bool) : ∃ c,
    Iter (nonempty 0) round (ask I)
      (four (masks σ k l) (setBits (acc I σ k)) [] [] [] b)
      (four [] (setBits (chosen I σ)) [] [] [] c) ((4*n+4)*l+1) := by
  induction l generalizing k b with
  | zero =>
    have : k = n := by omega
    subst k
    simp only [masks,acc,pre_all,inter_univ,mul_zero,zero_add]
    exact ⟨b,.stop (fun _ => rfl)⟩
  | succ l ih =>
    have hk : k < n := by omega
    have test : ∀ r, nonempty 0 (view (four (masks σ k (l+1)) (setBits (acc I σ k))
        [] [] [] b)) b r = true := by
      intro r
      change (masks σ k (l+1)).head?.isSome = true
      have hp : 0 < (masks σ k (l+1)).length := by
        rw [length_masks σ h.le]; exact Nat.mul_pos (by omega) (by omega)
      cases he : masks σ k (l+1) with
      | nil => rw [he] at hp; simp at hp
      | cons => rfl
    obtain ⟨w,step⟩ := run_row hm σ hk (masks σ (k+1) l) b
    obtain ⟨c,rest⟩ := ih (k:=k+1) (by omega) w
    have e : (4*n+4)*(l+1)+1 = (4*n+3) + ((4*n+4)*l+1) + 1 := by ring
    rw [e]
    refine ⟨c,.step (t:=4*n+3) test ?_ rest⟩
    rw [masks,dif_pos hk]
    exact step

def ready (σ : Order n) (b : Bool) : Store 3 :=
  four (masks σ 0 n) (setBits (∅ : Subsets n)) [] [] [] b

def steps (n : ℕ) := (4*n+4)*n+1 + (2*n+1)

theorem greedy_exec (hm : matroid I) (σ : Order n) (b : Bool) :
    ∃ c, Exec greedy (ask I) (ready σ b)
      (four [] [] [] [] [] c (setBits (chosen I σ)).reverse) (steps n) := by
  obtain ⟨c,h⟩ := all_rows hm σ (k:=0) (l:=n) (by simp) b
  have h' := (send_all (ask I) (setBits (chosen I σ)) [] c).exec
  rw [List.append_nil,size] at h'
  simp only [acc,pre_zero,inter_empty] at h
  exact ⟨c,h.exec.then_do h'⟩

end Pass
end
end BasisSampling.Program

-- SampleOrders
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
  {Q : Type} [Fintype Q] {P : Block 3 Q}

def orderLaw (I : Subsets n → Prop) (p : Fin n → ℚ) (r σ : Order n) :=
  weight I p r σ / ∑ τ, weight I p r τ

lemma law_orders (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    law (orderLaw I p r) := by
  have he := partition_pos hm hp hr
  constructor
  · intro σ
    exact div_nonneg (weight_nonneg hm hp hr σ) he.le
  · unfold orderLaw
    rw [← sum_div,div_self he.ne']

def masksOut (f : Order n → ℝ) : Entry 3 :=
  fun s c => ∃ σ b, s = Pass.ready σ b ∧ c = f σ

def Samples (P : Block 3 Q) (O : Oracle) (x : Bits) (μ : Order n → ℝ) (price : ℝ) :=
  ∀ (z : Test) (f : Order n → ℝ), (∀ σ, 0 ≤ f σ) →
    Flow P O z (point (init 3 x) (price * fee z + ∑ σ, μ σ * f σ)) (masksOut f)

def rest (I : Subsets n → Prop) (z : Test) (σ : Order n) : ℝ :=
  2 * Pass.steps n * fee z + (fee z + prize (setBits (chosen I σ)) z)

lemma rest_nonneg (I : Subsets n → Prop) (z : Test) (σ : Order n) : 0 ≤ rest I z σ := by
  unfold rest
  have := fee_nonneg z
  have := prize_nonneg (setBits (chosen I σ)) z
  positivity

lemma finish_greedy (hm : matroid I) (z : Test) :
    Flow Pass.greedy (ask I) z (masksOut (rest I z)) (haltAt z) := by
  apply Flow.collect
  rintro _ _ ⟨σ,b,rfl,rfl⟩
  obtain ⟨c,h⟩ := Pass.greedy_exec hm σ b
  apply h.post (add_nonneg (fee_nonneg z) (prize_nonneg _ z))
  simp [haltAt,Pass.four]

def overhead (n : ℕ) := 2 * Pass.steps n + 1

lemma expected_rest (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (price : ℝ) (z : Test) :
    price * fee z + ∑ σ, orderLaw I p r σ * rest I z σ =
      target (price + overhead n) (output I p r) z := by
  cases z with
  | none =>
    simp only [rest,fee,prize,target,mul_one,add_zero,← sum_mul,
      (law_orders hm hp hr).2,one_mul]
    simp [overhead]
  | some y =>
    simp only [rest,fee,prize,target,mul_zero,zero_add]
    unfold wordMass
    have e := push I p r (fun S => if setBits S = y then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at e
    rw [e]
    simp only [orderLaw,mul_ite,mul_one,mul_zero,sum_div,ite_div,zero_div]

def sampler (P : Block 3 Q) := close (seqBlock P Pass.greedy)

theorem sampler_correct (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {price : ℝ} (h : Samples P (ask I) (encode p) (orderLaw I p r) price) :
    cost (runs (compile (sampler P)) I p) (price + overhead n) ∧
    Dominated (runs (compile (sampler P)) I p) (output I p r) := by
  apply compile_correct (P := sampler P) (O := ask I) (x := encode p)
  intro z
  have g := (h z (rest I z) (rest_nonneg I z)).seq (finish_greedy hm z)
  rw [← expected_rest hm hp hr price z]
  exact g.close ⟨rfl,rfl⟩

lemma enlarge (a b n L : ℕ) :
    poly a b (n+L) + overhead n ≤ poly (a+10) (b+1) (n+L) := by
  let m := n+L+1
  have hm : 1 ≤ m := by unfold m; omega
  have h₁ : m^(b+1) ≤ m^(b+1+1) := Nat.pow_le_pow_right hm (by omega)
  have h₂ : (n+1)^2 ≤ m^(b+1+1) :=
    (Nat.pow_le_pow_left (show n+1 ≤ m by unfold m; omega) 2).trans
      (Nat.pow_le_pow_right hm (by omega))
  have h₃ : overhead n ≤ 10*(n+1)^2 := by unfold overhead Pass.steps; nlinarith
  unfold poly
  change (a+1)*m^(b+1)+overhead n ≤ (a+10+1)*m^(b+1+1)
  nlinarith [Nat.mul_le_mul_left (a+1) h₁]

theorem reduce_to_orders (P : Block 3 Q) (a b : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
      matroid I → Promised I p →
      ∃ r, MaxChain I p r ∧ Samples P (ask I) (encode p) (orderLaw I p r)
        (poly a b (n+(encode p).length))) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_machine (M := compile (sampler P)) (a := a+10) (b := b+1)
  intro n hn I p hm hp
  obtain ⟨r,hr,hP⟩ := h n hn I p hm hp
  obtain ⟨hc,hd⟩ := sampler_correct hm hp hr hP
  refine ⟨fun t => (hc t).trans ?_,r,hr,hd⟩
  exact_mod_cast enlarge a b n (encode p).length

end
end BasisSampling.Program

-- SlackSize
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r σ : Order n}

def denom (p : Fin n → ℚ) : ℕ := ∏ i, (p i).den

def N (p : Fin n → ℚ) : ℕ := n + (encode p).length + 2

lemma denom_pos (p : Fin n → ℚ) : 0 < denom p :=
  prod_pos fun i _ => (p i).den_pos

lemma one_denom (p : Fin n → ℚ) (i : Fin n) :
    (p i).den ∣ denom p := dvd_prod_of_mem _ (mem_univ i)

lemma denom_le (p : Fin n → ℚ) : denom p ≤ 2 ^ (encode p).length := by
  calc
    _ ≤ ∏ i, 2 ^ (ratBits (p i)).length := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      have h : (p i).den.log2+1 ≤ (ratBits (p i)).length := by
        simp [ratBits,codeNat,pack,bin]
        omega
      exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) h)
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum]
      apply Nat.pow_le_pow_right (by decide)
      simp only [encode,List.length_append,List.length_flatten,List.map_ofFn,List.sum_ofFn,
        Function.comp_def]
      omega

lemma integral_slack (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    ∃ z : ℤ, (denom p:ℝ) * slack I p S = z := by
  classical
  have he (i : Fin n) : ∃ w : ℤ, (denom p:ℝ)*(p i:ℝ) = w := by
    obtain ⟨k,hk⟩ := one_denom p i
    refine ⟨(k:ℤ)*(p i).num,?_⟩
    rw [hk,Rat.cast_def]
    push_cast
    have hd : (0:ℝ) < (p i).den := by exact_mod_cast (p i).den_pos
    field_simp
  choose w hw using he
  refine ⟨(denom p:ℤ)*rk I S - ∑ i ∈ S, w i,?_⟩
  simp [slack,mul_sub,mul_sum,hw]

lemma slack_le (hp : Promised I p) (S : Subsets n) : slack I p S ≤ n := by
  have h : rk I S ≤ n := by
    classical
    unfold rk
    apply Finset.sup_le
    intro A _
    exact (card_le_univ A).trans_eq (Fintype.card_fin n)
  obtain ⟨Q,hQ,_,hm⟩ := hp
  have hx : (0:ℝ) ≤ ∑ i ∈ S, (p i:ℝ) := by
    rw [expected_card Q hm]
    exact sum_nonneg fun B _ => mul_nonneg (hQ.1 B) (by positivity)
  exact (sub_le_self _ hx).trans (by exact_mod_cast h)

lemma inverse_le {S : Subsets n} (hs : 0 < slack I p S) :
    (slack I p S)⁻¹ ≤ (denom p:ℝ) := by
  obtain ⟨z,hz⟩ := integral_slack I p S
  have h0 : (0:ℝ) < denom p := by exact_mod_cast denom_pos p
  have h1 : (0:ℝ) < z := hz ▸ mul_pos h0 hs
  have h2 : (1:ℤ) ≤ z := by
    have : 0 < z := by exact_mod_cast h1
    omega
  rw [inv_le_iff_one_le_mul₀ hs,hz]
  exact_mod_cast h2

lemma free_le (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    (free I p r).card ≤ n+1 :=
  (card_le_card (sdiff_subset (s := range (n+1)) (t := tight I p r))).trans_eq (card_range _)

end
end BasisSampling.Program

-- MinMass
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r σ : Order n}

lemma n_le_N (p : Fin n → ℚ) : n+1 ≤ N p := by unfold N; omega

lemma pow_size (p : Fin n → ℚ) : (n:ℝ) ≤ 2 ^ N p := by
  have : n ≤ 2 ^ N p := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le (n_le_N p)))
  exact_mod_cast this

lemma pow_bound {k : ℕ} (h : k ≤ N p) : ((2:ℝ)^N p)^k ≤ 2^(N p ^ 2) := by
  rw [←pow_mul,sq]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h)

lemma card_orders (p : Fin n → ℚ) :
    (Fintype.card (Order n):ℝ) ≤ 2^(N p ^ 2) := by
  change (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ _
  rw [Fintype.card_perm,Fintype.card_fin]
  calc
    _ ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ ((2:ℝ)^N p)^n := pow_le_pow_left₀ (by positivity) (pow_size p) _
    _ ≤ _ := pow_bound (Nat.le_of_succ_le (n_le_N p))

lemma weight_upper (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Order n) : weight I p r σ ≤ 2^(N p ^ 2) := by
  classical
  by_cases hs : compatible I p r σ
  · rw [weight,if_pos hs]
    calc
      _ ≤ ∏ _i ∈ free I p r, (2:ℝ)^(N p) := by
        apply prod_le_prod
        · intro i _
          exact inv_nonneg.mpr (slack_nonneg hm hp _)
        intro i hi
        have h := lt_of_le_of_ne (slack_nonneg hm hp _) (not_tight hr hs hi).symm
        refine (inverse_le h).trans ?_
        have h' : denom p ≤ 2^N p := (denom_le p).trans
          (Nat.pow_le_pow_right (by decide) (by unfold N; omega))
        exact_mod_cast h'
      _ ≤ _ := by rw [prod_const]; exact pow_bound ((free_le _ _ _).trans (n_le_N p))
  · rw [weight,if_neg hs]; positivity

lemma weight_lower (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hs : compatible I p r σ) : 1 ≤ weight I p r σ * 2^(N p ^ 2) := by
  classical
  have he : weight I p r σ * (∏ i ∈ free I p r, slack I p (pre σ i)) = 1 := by
    rw [weight,if_pos hs,←prod_mul_distrib]
    exact prod_eq_one fun i hi => inv_mul_cancel₀ (not_tight hr hs hi)
  refine he.ge.trans (mul_le_mul_of_nonneg_left ?_ (weight_pos hm hp hr hs).le)
  calc
    _ ≤ ∏ _i ∈ free I p r, (2:ℝ)^(N p) :=
      prod_le_prod (fun _ _ => slack_nonneg hm hp _) (fun _ _ => (slack_le hp _).trans (pow_size p))
    _ ≤ _ := by rw [prod_const]; exact pow_bound ((free_le _ _ _).trans (n_le_N p))

theorem order_min (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hs : compatible I p r σ) :
    Walk.dyad (4 * N p ^ 2) ≤ orderLaw I p r σ := by
  have hu : ∑ τ, weight I p r τ ≤ (2:ℝ)^(N p ^ 2) * 2^(N p ^ 2) := by
    calc
      _ ≤ ∑ _τ : Order n, (2:ℝ)^(N p ^ 2) := sum_le_sum fun τ _ => weight_upper hm hp hr τ
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_orders p) (by positivity)
  have hl := weight_lower hm hp hr hs
  have hw := weight_pos hm hp hr hs
  rw [Walk.dyad,orderLaw,div_le_div_iff₀ (by positivity) (partition_pos hm hp hr),one_mul]
  refine hu.trans ?_
  calc
    _ ≤ (weight I p r σ * 2^(N p ^ 2)) * (2^(N p ^ 2) * 2^(N p ^ 2)) :=
      le_mul_of_one_le_left (by positivity) hl
    _ = weight I p r σ * 2^(N p ^ 2 + (N p ^ 2 + N p ^ 2)) := by
      rw [pow_add,pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hw.le

end
end BasisSampling.Program

-- OrderCorrection
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

abbrev Admissible (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  {σ : Order n // compatible I p r σ}

def stationary (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Admissible I p r → ℝ := fun σ => orderLaw I p r σ.val

lemma ignore_forbidden (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n)
    (f : Order n → ℝ) :
    ∑ σ, stationary I p r σ * f σ.val = ∑ σ, orderLaw I p r σ * f σ := by
  let S := univ.filter (compatible I p r)
  have he : ∀ σ, σ ∈ S ↔ compatible I p r σ := by simp [S]
  unfold stationary
  rw [← sum_subtype S he (fun σ => orderLaw I p r σ * f σ)]
  apply sum_subset (subset_univ _)
  intro σ _ h
  simp [orderLaw,weight,mt (he σ).mpr h]

lemma stationary_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    law (stationary I p r) := by
  refine ⟨fun σ => (law_orders hm hp hr).1 σ.val,?_⟩
  simpa only [mul_one,(law_orders hm hp hr).2] using ignore_forbidden I p r (fun _ => 1)

def inverseGap (p : Fin n → ℚ) := 65536 * (N p)^3
def stepsNeeded (p : Fin n → ℚ) (q : ℕ) :=
  2 * (4*N p ^ 2 + q + 1) * (inverseGap p)^2

lemma time_bound {φ : ℝ} (hφ : (inverseGap p : ℝ)⁻¹ ≤ φ) (q : ℕ) :
    2 * (((4 * N p^2 : ℕ) : ℝ)+q+1) ≤ stepsNeeded p q * φ^2 := by
  have hn : (0:ℝ) < inverseGap p := by unfold inverseGap N; positivity
  have he : 1 ≤ (inverseGap p : ℝ) * φ := by
    rw [mul_comm,← inv_le_iff_one_le_mul₀ hn]
    exact hφ
  have he' : (1:ℝ) ≤ (inverseGap p : ℝ)^2 * φ^2 := by
    rw [←mul_pow]
    nlinarith
  unfold stepsNeeded
  push_cast
  rw [mul_assoc (2 * _)]
  exact le_mul_of_one_le_right (by positivity) he'

theorem order_correction (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {W : Admissible I p r → Admissible I p r → ℝ} {φ : ℝ}
    (h : Walk.Flow (stationary I p r) W φ) (hφ : (inverseGap p : ℝ)⁻¹ ≤ φ)
    {v : Admissible I p r → ℝ} (hv : law v) (q : ℕ) :
    let μ := stationary I p r
    let ν := Walk.iterate μ W v (stepsNeeded p q)
    let d := Walk.dyad q
    (∀ σ, |ν σ - μ σ| ≤ d * μ σ) ∧ law (residual μ ν d) ∧
      ∀ σ, (1-d)*ν σ + d * residual μ ν d σ = μ σ := by
  exact Walk.finite_walk_correction h hv
    (fun σ => order_min hm hp hr σ.property) (time_bound hφ q)

end
end BasisSampling.Program

-- RareCoin
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Pass Walk

def pop : Atomic 3 := fun _ _ _ => (![.pop,.keep,.keep,.keep],.wait)
def trial : Guard 3 := fun x _ b => (x 0).isSome && b
def clear := loop (nonempty 0) (atom pop)
def toss := loop trial (atom pop)

def select {Q R : Type} (P : Block 3 Q) (T : Block 3 R) :=
  seqBlock toss (branch (nonempty 0) (seqBlock clear P) (seqBlock clear T))

variable {O : Oracle} {z : Test} {A : Entry 3} {Q R : Type}
  {P : Block 3 Q} {T : Block 3 R} {c d : ℝ}

def buffer (y : Bits) (b : Bool) (x : Bits) := four x y [] [] [] b

lemma remove (y : Bits) (b i : Bool) (x : Bits) :
    Exec (atom pop) O (buffer y b (i::x)) (buffer y b x) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro l; fin_cases l <;> rfl

lemma clear_exec (y : Bits) (b : Bool) (x : Bits) :
    Exec clear O (buffer y b x) (buffer y b []) (2*x.length+1) := by
  apply Iter.exec
  induction x with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact .step (fun _ => rfl) (remove y b i x) ih

def mix (q : ℕ) (c d : ℝ) := (1-dyad q)*c + dyad q*d

def due (z : Test) (c d : ℝ) (q : ℕ) :=
  2 * (2*(q:ℝ)+3) * fee z + mix q c d

def tailPay (z : Test) (c d : ℝ) (x : Bits) :=
  2 * (2*(x.length:ℝ)+2) * fee z + if x.isEmpty then d else c

lemma due_nn (hc : 0 ≤ c) (hd : 0 ≤ d) (q : ℕ) : 0 ≤ due z c d q := by
  have hf := fee_nonneg z
  have hp := dyad_pos q
  have hm := sub_nonneg.mpr (dyad_le q)
  unfold due mix
  positivity

lemma recur (z : Test) (c d : ℝ) (i : Bool) (x : Bits) :
    2 * fee z + (2 * fee z + due z c d x.length + tailPay z c d (i::x))/2 =
      due z c d (i::x).length := by
  simp [due,tailPay,mix,dyad,pow_succ]
  ring

def afterCoins (z : Test) (c d : ℝ) (y : Bits) (b : Bool) : Entry 3 :=
  fun a t => ∃ x, a = buffer y b x ∧ t = tailPay z c d x

lemma toss_rule (hc : 0 ≤ c) (hd : 0 ≤ d) (y : Bits) (b : Bool) (x : Bits) :
    Flow toss O z (point (buffer y b x) (due z c d x.length)) (afterCoins z c d y b) := by
  let J : Entry 3 := fun a t => ∃ x, a = buffer y b x ∧ t = due z c d x.length
  let K : Entry 3 := fun a t => ∃ i x,
    a = buffer y b (i::x) ∧ t = 2*fee z + due z c d x.length
  have body : Flow (atom pop) O z K J := by
    apply Flow.collect
    rintro _ _ ⟨i,x,rfl,rfl⟩
    have e := (remove (O:=O) y b i x).post (z:=z) (B:=J) (due_nn hc hd x.length)
      ⟨x,rfl,rfl⟩
    simpa using e
  have hh : Flow toss O z J (afterCoins z c d y b) := by
    apply loop_rule body
    rintro _ _ ⟨w,rfl,rfl⟩
    refine ⟨due_nn hc hd _,?_⟩
    cases w with
    | nil =>
      refine ⟨fun _ => tailPay z c d [],fun _ => ?_,?_⟩
      · exact ⟨[],rfl,rfl⟩
      · simp [tailPay,due,mix,dyad]
        exact le_of_eq (by ring)
    | cons i w =>
      refine ⟨fun r => if r then 2*fee z + due z c d w.length else tailPay z c d (i::w),
        ?_,(recur z c d i w).le⟩
      intro r
      cases r with
      | false => exact ⟨i::w,rfl,rfl⟩
      | true => exact ⟨i,w,rfl,rfl⟩
  exact hh.atPoint ⟨x,rfl,rfl⟩

lemma tail_rule {y : Bits} {b : Bool} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Flow P O z (point (buffer y b []) c) A)
    (g : Flow T O z (point (buffer y b []) d) A) :
    Flow (branch (nonempty 0) (seqBlock clear P) (seqBlock clear T))
      O z (afterCoins z c d y b) A := by
  let J (e : ℝ) : Entry 3 := fun a t => ∃ x, a = buffer y b x ∧
    t = 2 * (↑(2*x.length+1:ℕ) : ℝ) * fee z + e
  have hh (e : ℝ) (he : 0 ≤ e) :
      Flow clear O z (J e) (point (buffer y b []) e) := by
    apply Flow.collect
    rintro _ _ ⟨x,rfl,rfl⟩
    exact clear_exec y b x z e he
  apply branch_rule ((hh c hc).seq h) ((hh d hd).seq g)
  rintro _ _ ⟨x,rfl,rfl⟩
  have ht := fee_nonneg z
  refine ⟨?_,fun _ => 2 * (↑(2*x.length+1:ℕ) : ℝ) * fee z + if x.isEmpty then d else c,?_,?_⟩
  · unfold tailPay
    split <;> positivity
  · intro r
    cases x with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons i w => exact ⟨i::w,rfl,rfl⟩
  · unfold tailPay
    push_cast
    exact le_of_eq (by ring)

theorem select_rule {y : Bits} {b : Bool} (x : Bits) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Flow P O z (point (buffer y b []) c) A)
    (g : Flow T O z (point (buffer y b []) d) A) :
    Flow (select P T) O z (point (buffer y b x) (due z c d x.length)) A :=
  (toss_rule hc hd y b x).seq (tail_rule hc hd h g)

end Rare
end
end BasisSampling.Program

-- MixProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
open scoped Classical

variable {k n : ℕ} {O : Oracle} {Q R : Type} {z : Test} {A : Entry k} {a : Store k}

lemma Flow.increase {P : Block k Q} {c d : ℝ} (h : Flow P O z (point a c) A)
    (hcd : c ≤ d) : Flow P O z (point a d) A := by
  obtain ⟨J,g,hJ⟩ := h
  let K : Account k Q := fun q a t => ∃ v, J q a v ∧ v ≤ t
  refine ⟨K,?_,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨c,g _ _ ⟨rfl,rfl⟩,hcd⟩
  · rintro q a c ⟨v,hv,he⟩
    obtain ⟨hn,w,hw,hp⟩ := hJ q a v hv
    refine ⟨hn.trans he,w,?_,hp.trans he⟩
    intro b
    specialize hw b
    unfold after at hw ⊢
    cases e : (P.step q (view a) a.reply b).1 <;> rw [e] at hw
    · exact hw
    · exact ⟨_,hw,le_rfl⟩

namespace Rare
open Walk

variable {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {P : Block 3 Q} {T : Block 3 R}

def spend {α : Type} [Fintype α] (z : Test) (c : ℝ) (ν f : α → ℝ) : ℝ :=
  c * fee z + ∑ σ, ν σ * f σ

lemma spend_nonneg {α : Type} [Fintype α] {c : ℝ} (hc : 0 ≤ c)
    {ν f : α → ℝ} (h : law ν) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ spend z c ν f :=
  add_nonneg (mul_nonneg hc (fee_nonneg z)) (sum_nonneg fun i _ => mul_nonneg (h.1 i) (hf i))

def total (q : ℕ) (c d : ℝ) : ℝ := 2 * (2*(q:ℝ)+3) + mix q c d

lemma due_eq {α : Type} [Fintype α] (z : Test) (q : ℕ) (c d : ℝ) (μ ν ρ f : α → ℝ)
    (he : ∀ i, (1-dyad q)*ν i + dyad q*ρ i = μ i) :
    due z (spend z c ν f) (spend z d ρ f) q = spend z (total q c d) μ f := by
  have hh : ∑ i, μ i * f i =
      (1-dyad q)*(∑ i, ν i * f i) + dyad q*(∑ i, ρ i * f i) := by
    simp_rw [←he,add_mul,mul_assoc]
    rw [sum_add_distrib,mul_sum,mul_sum]
  unfold due spend total mix
  rw [hh]
  ring

def Draw (P : Block 3 Q) (O : Oracle) (y : Bits) (b : Bool)
    (ν : Admissible I p r → ℝ) (c : ℝ) :=
  ∀ (z : Test) (f : Order n → ℝ), (∀ σ, 0 ≤ f σ) →
    Program.Flow P O z (point (buffer y b []) (spend z c ν (fun σ => f σ.val))) (masksOut f)

theorem exact_branches {x y : Bits} {b : Bool} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    {ν ρ : Admissible I p r → ℝ} (hn : law ν) (hr : law ρ)
    (he : ∀ σ, (1-dyad x.length)*ν σ + dyad x.length*ρ σ = stationary I p r σ)
    (h : Draw P O y b ν c) (g : Draw T O y b ρ d)
    (z : Test) (f : Order n → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    Program.Flow (select P T) O z (point (buffer y b x)
      (spend z (total x.length c d) (orderLaw I p r) f)) (masksOut f) := by
  have h' := select_rule x (spend_nonneg hc hn (fun σ => hf σ.val))
    (spend_nonneg hd hr (fun σ => hf σ.val)) (h z f hf) (g z f hf)
  rw [due_eq z x.length c d (stationary I p r) ν ρ _ he] at h'
  unfold spend at h' ⊢
  rw [ignore_forbidden I p r f] at h'
  exact h'

theorem exact_walk {S : Type} {L : Block 3 S} {x y : Bits} {b : Bool} {c d e : ℝ}
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {W : Admissible I p r → Admissible I p r → ℝ} {φ : ℝ}
    (hw : Walk.Flow (stationary I p r) W φ) (hφ : (inverseGap p : ℝ)⁻¹ ≤ φ)
    {v : Admissible I p r → ℝ} (hv : law v)
    {s : ℕ} (start : Exec L (ask I) (init 3 (encode p)) (buffer y b x) s)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 2*s + total x.length c d ≤ e)
    (h : Draw P (ask I) y b (iterate (stationary I p r) W v (stepsNeeded p x.length)) c)
    (g : Draw T (ask I) y b (residual (stationary I p r)
      (iterate (stationary I p r) W v (stepsNeeded p x.length)) (dyad x.length)) d) :
    Samples (seqBlock L (select P T)) (ask I) (encode p) (orderLaw I p r) e := by
  intro z f hf
  obtain ⟨_,hρ,hid⟩ := order_correction hm hp hr hw hφ hv x.length
  have hs := exact_branches hc hd (iter_law hw hv _) hρ hid h g z f hf
  have ht : 0 ≤ total x.length c d := by
    have := sub_nonneg.mpr (dyad_le x.length)
    have := dyad_pos x.length
    unfold total mix
    positivity
  apply ((start z _ (spend_nonneg ht (law_orders hm hp hr) hf)).seq hs).increase
  unfold spend
  linarith only [mul_le_mul_of_nonneg_right he (fee_nonneg z)]

end Rare
end
end BasisSampling.Program

-- RareCost
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Walk

lemma discount (K m : ℕ) :
    dyad (m^3) * 2^(K*m^2) ≤ (2:ℝ)^(K^3) := by
  have he : K*m^2 ≤ K^3 + m^3 := by
    rcases le_total m K with h|h
    · calc
        _ ≤ K*K^2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left h 2)
        _ = K^3 := by ring
        _ ≤ _ := Nat.le_add_right _ _
    · calc
        _ ≤ m*m^2 := Nat.mul_le_mul_right _ h
        _ = m^3 := by ring
        _ ≤ _ := Nat.le_add_left _ _
  rw [dyad,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

def factor (K a : ℕ) := (3+2^(K^3))*(a+1)+38

lemma poly_inflate (a b t : ℕ) : poly a b t ≤ (a+1)*(t+1)^(b+2+1) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

lemma cube_inflate (b t : ℕ) : 2*(2*(t+2)^3+3) ≤ 38*(t+1)^(b+2+1) := by
  have ht := Nat.pow_le_pow_right (n:=t+1) (by omega) (show 3 ≤ b+2+1 by omega)
  nlinarith [Nat.zero_le (t^2),Nat.zero_le (t^3)]

lemma price_bound {K a b t s : ℕ} {c d : ℝ} (hc : 0 ≤ c)
    (hs : s ≤ poly a b t) (h₁ : c ≤ poly a b t)
    (h₂ : d ≤ (2:ℝ)^(K*(t+2)^2) * poly a b t) :
    2*(s:ℝ) + total ((t+2)^3) c d ≤ poly (factor K a) (b+2) t := by
  have hs' : (s:ℝ) ≤ poly a b t := by exact_mod_cast hs
  have hm := dyad_pos ((t+2)^3)
  have he : dyad ((t+2)^3) * d ≤ (2:ℝ)^(K^3) * poly a b t := by
    refine (mul_le_mul_of_nonneg_left h₂ hm.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (discount K (t+2)) (by positivity)
  have h₃ : (3+2^(K^3)) * poly a b t + 2*(2*(t+2)^3+3) ≤ poly (factor K a) (b+2) t := by
    have hu := Nat.mul_le_mul_left (3+2^(K^3)) (poly_inflate a b t)
    have hh := Nat.add_le_add hu (cube_inflate b t)
    refine hh.trans ?_
    unfold poly factor
    rw [←Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h₄ : (3+(2:ℝ)^(K^3)) * poly a b t + 2*(2*(((t+2)^3:ℕ):ℝ)+3) ≤
      poly (factor K a) (b+2) t := by exact_mod_cast h₃
  unfold total mix
  linarith only [hs',h₁,he,h₄,mul_nonneg hm.le hc]

end Rare
end
end BasisSampling.Program

-- LengthProduct
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Pass

def marks (n : ℕ) : Bits := List.replicate n false

def pair (s : Bool) (x y u v : Bits) : Store 3 :=
  if s then four x y u v [] false else four u y x v [] false

def markOne (s : Bool) : Atomic 3 := fun x _ _ =>
  let t := Edit.push ((x 1).getD false)
  (if s then ![.keep,.pop,.push false,t] else ![.push false,.pop,.keep,t],.wait)

def backOne : Atomic 3 := fun x _ _ =>
  (![.keep,.push ((x 3).getD false),.keep,.pop],.wait)

def decOne (s : Bool) : Atomic 3 := fun _ _ _ =>
  (if s then ![.pop,.keep,.keep,.keep] else ![.keep,.keep,.pop,.keep],.wait)

def markAll (s : Bool) := loop (nonempty 1) (atom (markOne s))
def backAll := loop (nonempty 3) (atom backOne)
def addLen (s : Bool) := seqBlock (atom (decOne s)) (seqBlock (markAll s) backAll)
def active (s : Bool) := nonempty (if s then 0 else 2)
def timesLen (s : Bool) := loop (active s) (addLen s)
def price (m k : ℕ) := (4*m+4)*k+1

variable (O : Oracle) (s : Bool)

lemma markStep (x y v : Bits) (a : ℕ) (i : Bool) :
    Exec (atom (markOne s)) O (pair s x (i::y) (marks a) v)
      (pair s x y (marks (a+1)) (i::v)) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases s <;> rfl)
  intro j; fin_cases j <;> cases s <;> rfl

lemma backStep (x y u v : Bits) (i : Bool) :
    Exec (atom backOne) O (pair s x y u (i::v))
      (pair s x (i::y) u v) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases s <;> rfl)
  intro j; fin_cases j <;> cases s <;> rfl

lemma decStep (x y u : Bits) (i : Bool) :
    Exec (atom (decOne s)) O (pair s (i::x) y u [])
      (pair s x y u []) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases s <;> rfl)
  intro j; fin_cases j <;> cases s <;> rfl

lemma markIter (x y v : Bits) (a : ℕ) :
    Iter (nonempty 1) (atom (markOne s)) O (pair s x y (marks a) v)
      (pair s x [] (marks (a+y.length)) (y.reverse++v)) (2*y.length+1) := by
  induction y generalizing v a with
  | nil => exact .stop (fun _ => by cases s <;> rfl)
  | cons i y ih =>
    have h := Iter.step (g := nonempty 1) (fun _ => by cases s <;> rfl)
      (markStep O s x y v a i) (ih (i::v) (a+1))
    simpa [show 1+(2*y.length+1)+1 = 2*(y.length+1)+1 by omega,
      show a+1+y.length = a+(y.length+1) by omega] using h

lemma backIter (x y u v : Bits) :
    Iter (nonempty 3) (atom backOne) O (pair s x y u v)
      (pair s x (v.reverse++y) u []) (2*v.length+1) := by
  induction v generalizing y with
  | nil => exact .stop (fun _ => by cases s <;> rfl)
  | cons i v ih =>
    have h := Iter.step (g := nonempty 3) (fun _ => by cases s <;> rfl)
      (backStep O s x y u v i) (ih (i::y))
    simpa [show 1+(2*v.length+1)+1 = 2*(v.length+1)+1 by omega] using h

lemma addExec (x y : Bits) (a : ℕ) (i : Bool) :
    Exec (addLen s) O (pair s (i::x) y (marks a) [])
      (pair s x y (marks (a+y.length)) []) (4*y.length+3) := by
  have h := (markIter O s x y [] a).exec
  simp only [List.append_nil] at h
  have g := (backIter O s x [] (marks (a+y.length)) y.reverse).exec
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at g
  rw [show 4*y.length+3 = 1+(2*y.length+1+(2*y.length+1)) by omega]
  exact (decStep O s x y _ i).then_do (h.then_do g)

lemma timesIter (x y : Bits) (a : ℕ) :
    Iter (active s) (addLen s) O (pair s x y (marks a) [])
      (pair s [] y (marks (a+y.length*x.length)) []) (price y.length x.length) := by
  induction x generalizing a with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero,price,zero_add]
    exact .stop (fun _ => by cases s <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g := active s) (fun _ => by cases s <;> rfl)
      (addExec O s x y a i) (ih (a+y.length))
    rw [List.length_cons,show a+y.length*(x.length+1) = a+y.length+y.length*x.length by ring,
      show price y.length (x.length+1) = (4*y.length+3)+price y.length x.length+1 by unfold price; ring]
    exact h

lemma timesExec (k : ℕ) (y : Bits) :
    Exec (timesLen s) O (pair s (marks k) y [] [])
      (pair s [] y (marks (y.length*k)) []) (price y.length k) := by
  simpa only [timesLen,marks,List.length_replicate,zero_add,List.replicate_zero] using
    (timesIter O s (marks k) y 0).exec

end Rare
end
end BasisSampling.Program

-- InputCube
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Pass

def pad : Atomic 3 := fun _ _ _ => (![.push false,.keep,.keep,.keep],.wait)
def strip : Atomic 3 := fun _ _ _ => (![.keep,.pop,.keep,.keep],.wait)
def go : Atomic 3 := fun x _ _ =>
  (![.pop,.keep,.keep,.push ((x 0).getD false)],.wait)
def count : Atomic 3 := fun x _ _ =>
  (![.push false,.push ((x 3).getD false),.keep,.pop],.wait)
def readInput := loop (nonempty 0) (atom go)
def seed := loop (nonempty 3) (atom count)
def twice (a : Atomic 3) := seqBlock (atom a) (atom a)
def padded (x : Bits) : Bits := false::false::x
def place := seqBlock readInput seed
def raiseCube := seqBlock (timesLen true) (timesLen false)
def setup := seqBlock (twice pad) (seqBlock place (seqBlock raiseCube (twice strip)))
def setupTime (L : ℕ) :=
  let m := L+2
  2+((2*m+1+(2*m+1))+(price m m+price m (m^2)+2))

variable (O : Oracle)

lemma goExec (i : Bool) (x v : Bits) :
    Exec (atom go) O (four (i::x) [] [] v [] false)
      (four x [] [] (i::v) [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma countExec (i : Bool) (a : ℕ) (y v : Bits) :
    Exec (atom count) O (four (marks a) y [] (i::v) [] false)
      (four (marks (a+1)) (i::y) [] v [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma readIter (x v : Bits) :
    Iter (nonempty 0) (atom go) O (four x [] [] v [] false)
      (four [] [] [] (x.reverse++v) [] false) (2*x.length+1) := by
  induction x generalizing v with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g := nonempty 0) (fun _ => rfl) (goExec O i x v) (ih (i::v))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h

lemma seedIter (a : ℕ) (y v : Bits) :
    Iter (nonempty 3) (atom count) O (four (marks a) y [] v [] false)
      (four (marks (a+v.length)) (v.reverse++y) [] [] [] false) (2*v.length+1) := by
  induction v generalizing a y with
  | nil => exact .stop (fun _ => rfl)
  | cons i v ih =>
    have h := Iter.step (g := nonempty 3) (fun _ => rfl) (countExec O i a y v) (ih (a+1) (i::y))
    simpa [show 1+(2*v.length+1)+1 = 2*(v.length+1)+1 by omega,
      show a+1+v.length = a+(v.length+1) by omega] using h

lemma placeExec (x : Bits) :
    Exec place O (four x [] [] [] [] false) (four (marks x.length) x [] [] [] false)
      (2*x.length+1+(2*x.length+1)) := by
  have h := (readIter O x []).exec
  have g := (seedIter O 0 [] x.reverse).exec
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,zero_add] at h g
  exact h.then_do g

lemma cubeExec (x : Bits) :
    Exec raiseCube O (four (marks x.length) x [] [] [] false)
      (four (marks (x.length^3)) x [] [] [] false) (price x.length x.length+price x.length (x.length^2)) := by
  have h := timesExec O true x.length x
  have g := timesExec O false (x.length^2) x
  rw [←sq] at h
  rw [show x.length*x.length^2 = x.length^3 by ring] at g
  exact h.then_do g

lemma padExec (x : Bits) :
    Exec (atom pad) O (four x [] [] [] [] false) (four (false::x) [] [] [] [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma stripExec (u x : Bits) :
    Exec (atom strip) O (four u (false::x) [] [] [] false) (four u x [] [] [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

theorem setup_exec (x : Bits) :
    Exec setup O (init 3 x) (buffer x false (marks ((x.length+2)^3))) (setupTime x.length) := by
  have h : init 3 x = four x [] [] [] [] false := by
    refine store_eq ?_ rfl rfl rfl
    intro j; fin_cases j <;> rfl
  rw [h]
  have f := (padExec O x).then_do (padExec O (false::x))
  have g := (stripExec O (marks ((padded x).length^3)) (false::x)).then_do
    (stripExec O _ x)
  exact f.then_do ((placeExec O (padded x)).then_do ((cubeExec O (padded x)).then_do g))

end Rare
end
end BasisSampling.Program

-- PrecisionProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Walk
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
  {Q R : Type} {P : Block 3 Q} {T : Block 3 R}

lemma dimension_le (p : Fin n → ℚ) : n ≤ (encode p).length := by
  have he : n ≤ ∑ i, (ratBits (p i)).length := by
    calc
      _ = ∑ _ : Fin n, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simp [ratBits,codeNat,pack,bin]
        omega
  simp only [encode,List.length_append,List.length_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_def]
  exact he.trans (Nat.le_add_left _ _)

lemma setup_bound (a b L : ℕ) :
    setupTime L ≤ poly (a+100) (b+2) L := by
  calc
    _ ≤ 100*(L+1)^3 := by
      unfold setupTime price
      nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]
    _ ≤ _ := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))

lemma mon_poly {a b L c d M : ℕ} (h : a ≤ c) (k : b ≤ d) (l : L ≤ M) :
    poly a b L ≤ poly c d M :=
  Nat.mul_le_mul (Nat.succ_le_succ h) ((Nat.pow_le_pow_left (Nat.succ_le_succ l) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ k)))

def precise (x : Bits) := (x.length+2)^3
def costly (a b K L : ℕ) : ℝ := (2:ℝ)^(K*(L+2)^2) * poly a b L

lemma uniform_price (a b K n L : ℕ) :
    2*(setupTime L : ℝ) + total ((L+2)^3) (poly a b L) (costly a b K L)
      ≤ poly (factor K (a+100)) (b+2+2) (n+L) := by
  have h : poly a b L ≤ poly (a+100) (b+2) L :=
    mon_poly (by omega) (by omega) le_rfl
  have e : (poly a b L : ℝ) ≤ poly (a+100) (b+2) L := by exact_mod_cast h
  refine (price_bound (K:=K) (by positivity) (setup_bound a b L) e
    (mul_le_mul_of_nonneg_left e (by positivity))).trans ?_
  exact_mod_cast mon_poly le_rfl le_rfl (Nat.le_add_left L n)

def program (P : Block 3 Q) (T : Block 3 R) := seqBlock setup (select P T)

def Branches (P : Block 3 Q) (T : Block 3 R) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : Prop :=
  ∃ (W : Admissible I p r → Admissible I p r → ℝ) (φ : ℝ) (v : Admissible I p r → ℝ),
    Walk.Flow (stationary I p r) W φ ∧ (inverseGap p : ℝ)⁻¹ ≤ φ ∧ law v ∧
    let x := encode p
    let μ := stationary I p r
    let ν := iterate μ W v (stepsNeeded p (precise x))
    Draw P (ask I) x false ν (poly a b x.length) ∧
    Draw T (ask I) x false (residual μ ν (dyad (precise x))) (costly a b K x.length)

theorem from_branches {a b K : ℕ} (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (h : Branches P T a b K I p r) :
    Samples (program P T) (ask I) (encode p) (orderLaw I p r)
      (poly (factor K (a+100)) (b+2+2) (n+(encode p).length)) := by
  obtain ⟨W,φ,v,hw,hφ,hv,hg⟩ := h
  obtain ⟨hP,hT⟩ := hg
  have st := setup_exec (ask I) (encode p)
  have he : (marks (precise (encode p))).length = precise (encode p) := List.length_replicate
  refine exact_walk hm hp hr hw hφ hv st (c := poly a b (encode p).length)
    (d := costly a b K (encode p).length) (by positivity)
    (by unfold costly; positivity) ?_ ?_ ?_
  · rw [show (marks (((encode p).length+2)^3)).length = precise (encode p) from he]
    exact uniform_price a b K n _
  · rw [show (marks (((encode p).length+2)^3)).length = precise (encode p) from he]
    exact hP
  · rw [show (marks (((encode p).length+2)^3)).length = precise (encode p) from he]
    exact hT

theorem reduce_to_branches [Fintype Q] [Fintype R]
    (P : Block 3 Q) (T : Block 3 R) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
      matroid I → Promised I p → ∃ r, MaxChain I p r ∧ Branches P T a b K I p r) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_orders (program P T) (factor K (a+100)) (b+2+2)
  intro n hn I p hm hp
  obtain ⟨r,hr,hg⟩ := h n hn I p hm hp
  exact ⟨r,hr,from_branches hm hp hr hg⟩

end Rare
end
end BasisSampling.Program

-- UniformBits
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Pass Rare

def word : ℕ → ℕ → Bits → Bits
  | 0, _, x => x
  | k+1, i, x =>
    if i < 2^k then word k i (false::x) else word k (i-2^k) (true::x)

def state (y : Bits) (b : Bool) (k : ℕ) (x : Bits) : Store 3 :=
  four (marks k) y x [true] [] b
def flip : Atomic 3 := fun _ _ i => (![.pop,.keep,.push i,.keep],.wait)
def roll := loop (nonempty 0) (atom flip)
def price (z : Test) (k : ℕ) (v : ℕ → ℝ) :=
  2 * (2*(k:ℝ) + 1) * fee z + (∑ i ∈ range (2^k), v i) / (2:ℝ)^k
def half (v : ℕ → ℝ) (k : ℕ) (b : Bool) :=
  if b then (fun i => v (2^k+i)) else v

lemma cost_eq (z : Test) (k : ℕ) (v : ℕ → ℝ) :
    2*fee z + (2*fee z + (price z k (half v k true) + price z k (half v k false))/2)
      = price z (k+1) v := by
  simp only [price,half,if_true,Bool.false_eq_true,if_false,pow_succ,
    Nat.mul_two,sum_range_add,Nat.cast_succ]
  field_simp
  ring

lemma price_nn {v : ℕ → ℝ} (z : Test) (k : ℕ) (h : ∀ i, i < 2^k → 0 ≤ v i) :
    0 ≤ price z k v :=
  add_nonneg (mul_nonneg (by positivity) (fee_nonneg z))
    (div_nonneg (sum_nonneg fun i hi => h i (mem_range.mp hi)) (by positivity))

def accept (B : Entry 3) (y : Bits) (b : Bool) (k : ℕ) (x : Bits) (v : ℕ → ℝ) :=
  ∀ i, i < 2^k → 0 ≤ v i ∧ B (state y b 0 (word k i x)) (v i)

variable {O : Oracle} {z : Test} {y x : Bits} {b : Bool} {B : Entry 3} {v : ℕ → ℝ} {k : ℕ}

lemma split_accept (h : accept B y b (k+1) x v) (r : Bool) :
    accept B y b k (r::x) (half v k r) := by
  intro i hi
  cases r
  · have g := h i (by rw [pow_succ]; omega)
    rw [word,if_pos hi] at g
    exact g
  · have g := h (2^k+i) (by rw [pow_succ]; omega)
    rw [word,if_neg (by omega),Nat.add_sub_cancel_left] at g
    exact g

lemma tick (O : Oracle) (y : Bits) (b : Bool) (k : ℕ) (x : Bits) (r : Bool) :
    let a := state y b (k+1) x
    let u := flip (view a) a.reply r
    update O a u.1 u.2 = state y b k (r::x) := by
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

theorem roll_rule (h : accept B y b k x v) :
    Flow roll O z (point (state y b k x) (price z k v)) B := by
  let bodyCost (j : ℕ) (u : ℕ → ℝ) :=
    2*fee z + (price z j (half u j true) + price z j (half u j false))/2
  let J : Entry 3 := fun a c => ∃ j w u, a = state y b j w ∧
    c = price z j u ∧ accept B y b j w u
  let T : Entry 3 := fun a c => ∃ j w u, a = state y b (j+1) w ∧
    c = bodyCost j u ∧ accept B y b (j+1) w u
  have body : Flow (atom flip) O z T J := by
    apply atom_rule
    rintro _ _ ⟨j,w,u,rfl,rfl,hu⟩
    have hu' (r : Bool) : 0 ≤ price z j (half u j r) :=
      price_nn z j (fun i hi => (split_accept hu r i hi).1)
    have ht := hu' true
    have hf := hu' false
    have hn := fee_nonneg z
    refine ⟨by unfold bodyCost; positivity,fun r => price z j (half u j r),?_,le_rfl⟩
    exact fun r => ⟨j,r::w,half u j r,tick O y b j w r,rfl,split_accept hu r⟩
  have main : Flow roll O z J B := by
    apply loop_rule body
    rintro _ _ ⟨j,w,u,rfl,rfl,hu⟩
    refine ⟨price_nn z j (fun i hi => (hu i hi).1),?_⟩
    cases j with
    | zero =>
      refine ⟨fun _ => u 0,fun _ => (hu 0 (by decide)).2,?_⟩
      simp [price]
    | succ j =>
      refine ⟨fun _ => bodyCost j u,fun _ => ?_,?_⟩
      · exact ⟨j,w,u,rfl,rfl,hu⟩
      · unfold bodyCost
        linarith only [cost_eq z j u]
  exact main.atPoint ⟨k,x,v,rfl,rfl,h⟩

end BitsDraw
end
end BasisSampling.Program

-- Rejection
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Pass

def drawCost (k d : ℕ) : ℝ := 2*(2+2*(2*(k:ℝ)+1)+2*d)+2
def due (z : Test) (k d : ℕ) (e : ℝ) := drawCost k d * fee z + e
def tailCost (z : Test) (k d W : ℕ) (e : ℝ) (g : ℕ → ℝ) (i : ℕ) :=
  2*d*fee z + if i<W then 2*fee z + g i else due z k d e

lemma due_nn (z : Test) (k d : ℕ) {e : ℝ} (he : 0 ≤ e) : 0 ≤ due z k d e := by
  have := fee_nonneg z
  unfold due drawCost
  positivity

lemma split_sum {W N : ℕ} (h : W ≤ N) (a b : ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, if i<W then a+g i else b)
      = W*a + (∑ i ∈ range W, g i) + ((N:ℝ)-W)*b := by
  conv_lhs => arg 1; rw [←Nat.add_sub_of_le h]
  rw [sum_range_add]
  have h₁ : ∀ i ∈ range W, (if i<W then a+g i else b) = a+g i :=
    fun i hi => if_pos (mem_range.mp hi)
  rw [sum_congr rfl h₁,sum_add_distrib]
  simp [Nat.cast_sub h]

lemma pay_trial (z : Test) (k d W : ℕ) (g : ℕ → ℝ) (e : ℝ)
    (lo : W ≤ 2^k) (hi : 2^k ≤ 2*W)
    (hs : ∑ i ∈ range W, g i = W*e) :
    2*fee z + price z k (tailCost z k d W e g) ≤ due z k d e := by
  unfold price tailCost
  rw [sum_add_distrib,split_sum lo,hs,sum_const,card_range,nsmul_eq_mul]
  push_cast
  rw [←add_assoc,← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have he : (2:ℝ)^k ≤ 2*W := by exact_mod_cast hi
  have hu : 0 ≤ (2+2*(2*(k:ℝ)+1)+2*d)*fee z := by
    have := fee_nonneg z
    positivity
  unfold due drawCost
  linarith only [mul_le_mul_of_nonneg_right he hu]

def reject {Q : Type} (P : Block 3 Q) := loop (nonempty 3) (seqBlock roll P)

variable {Q : Type} {P : Block 3 Q} {O : Oracle} {z : Test} {y : Bits} {b : Bool}
    {k d W : ℕ} {e : ℝ} {g : ℕ → ℝ} {C : Entry 3}

def result (z : Test) (C : Entry 3) (a : Store 3) (c : ℝ) :=
  a.regs 3 = [] ∧ ∃ t, C a t ∧ 0 ≤ t ∧ c = 2*fee z+t

def waiting (z : Test) (C : Entry 3) (y : Bits) (b : Bool) (k d : ℕ) (e : ℝ) : Entry 3 :=
  fun a c => point (state y b k []) (due z k d e) a c ∨ result z C a c

def decodeSpec (P : Block 3 Q) (O : Oracle) (C : Entry 3)
    (y : Bits) (b : Bool) (k d W : ℕ) (g : ℕ → ℝ) :=
  ∀ i, i < 2^k → ∃ a t, Exec P O (state y b 0 (word k i [])) a t ∧ t ≤ d ∧
    if i < W then a.regs 3 = [] ∧ C a (g i) else a = state y b k []

theorem reject_rule (lo : W ≤ 2^k) (hi : 2^k ≤ 2*W) (he : 0 ≤ e)
    (hg : ∀ i, i < W → 0 ≤ g i) (hs : ∑ i ∈ range W, g i = W*e)
    (h : decodeSpec P O C y b k d W g) :
    Flow (reject P) O z (point (state y b k []) (due z k d e)) C := by
  let J := waiting z C y b k d e
  let v := tailCost z k d W e g
  let T : Entry 3 := fun a c => ∃ i, i < 2^k ∧ a = state y b 0 (word k i []) ∧ c = v i
  have hn := fee_nonneg z
  have ha := due_nn z k d he
  have hv : accept T y b k [] v := by
    intro i hi
    refine ⟨?_,i,hi,rfl,rfl⟩
    unfold v tailCost
    split
    · have := hg i (by assumption)
      positivity
    · positivity
  have hd : Flow P O z T J := by
    apply Flow.collect
    rintro _ _ ⟨i,hi,rfl,rfl⟩
    obtain ⟨a,t,hP,ht,hout⟩ := h i hi
    have ht' : 2*(t:ℝ)*fee z ≤ 2*d*fee z :=
      mul_le_mul_of_nonneg_right (by gcongr) hn
    unfold v tailCost
    by_cases hw : i < W
    · rw [if_pos hw] at hout ⊢
      have hi' := hg i hw
      exact (hP.post (z:=z) (B:=J) (show 0 ≤ 2*fee z+g i by positivity)
        (Or.inr ⟨hout.1,g i,hout.2,hi',rfl⟩)).increase (by linarith)
    · rw [if_neg hw] at hout ⊢
      subst a
      exact (hP.post (z:=z) (B:=J) ha (Or.inl ⟨rfl,rfl⟩)).increase (by linarith)
  have body := (roll_rule (O:=O) (z:=z) hv).seq hd
  have hh : Flow (reject P) O z J C := by
    apply loop_rule body
    rintro _ _ (⟨rfl,rfl⟩|⟨hm,u,hu,hu',rfl⟩)
    · refine ⟨ha,fun _ => price z k v,fun _ => ⟨rfl,rfl⟩,?_⟩
      unfold v
      linarith only [pay_trial z k d W g e lo hi hs]
    · refine ⟨by positivity,fun _ => u,?_,by linarith⟩
      intro r
      simpa [nonempty,view,hm] using hu
  exact hh.atPoint (Or.inl ⟨rfl,rfl⟩)

end BitsDraw
end
end BasisSampling.Program

-- IntegerDraw
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Pass Rare
open scoped Classical
variable {α : Type}

def pick (a : α) (w : α → ℕ) : List α → ℕ → α
  | [], _ => a
  | x::xs, i => if i < w x then x else pick a w xs (i-w x)

lemma pick_sum (a : α) (w : α → ℕ) (f : α → ℝ) (xs : List α) :
    (∑ i ∈ range (xs.map w).sum, f (pick a w xs i)) =
      (xs.map (fun x => (w x:ℝ)*f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,sum_range_add]
    have h : ∀ i ∈ range (w x), f (pick a w (x::xs) i) = f x := by
      intro i hi
      rw [pick,if_pos (mem_range.mp hi)]
    rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]
    simp only [pick,show ∀ i, ¬w x + i < w x from fun i => by omega,if_false,Nat.add_sub_cancel_left,ih]

lemma count_codes {W : ℕ} (h : 0 < W) : W ≤ 2^(Nat.clog 2 W) ∧ 2^(Nat.clog 2 W) < 2*W := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rcases Nat.eq_or_lt_of_le h with e|e
  · subst W
    decide
  · have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) e
    have h₂ := Nat.clog_pos (by decide : 1 < 2) e
    calc
      _ = 2*2^(Nat.clog 2 W).pred := by rw [←pow_succ']; exact congrArg (fun m : ℕ => (2:ℕ)^m) (Nat.succ_pred_eq_of_pos h₂).symm
      _ < _ := Nat.mul_lt_mul_of_pos_left h₁ (by decide)

structure Table [Fintype α] (ν : α → ℝ) where
  xs : List α
  fallback : α
  w : α → ℕ
  unique : xs.Nodup
  all : ∀ a, a ∈ xs
  positive : 0 < (xs.map w).sum
  represents : ∀ a, (w a:ℝ) = (xs.map w).sum * ν a

namespace Table
variable [Fintype α] {ν : α → ℝ} (t : Table ν)
def size := (t.xs.map t.w).sum
def bits := Nat.clog 2 t.size
def select := pick t.fallback t.w t.xs

lemma expectation (f : α → ℝ) :
    (∑ i ∈ range t.size, f (t.select i)) = t.size * ∑ a, ν a * f a := by
  classical
  have hall : t.xs.toFinset = univ := by ext a; simp [t.all a]
  unfold size select
  rw [pick_sum,←List.sum_toFinset _ t.unique,hall,mul_sum]
  exact sum_congr rfl (fun a _ => by rw [t.represents a,mul_assoc])
end Table

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q R : Type} {P : Block 3 Q} {U : Block 3 R} {O : Oracle}
    {ν : Admissible I p r → ℝ} {y u : Bits} {b c : Bool} {d s : ℕ}

def Decoder (P : Block 3 Q) (O : Oracle) (t : Table ν) (y : Bits) (b : Bool) (d : ℕ) :=
  ∀ i, i < 2^t.bits → ∃ t', t' ≤ d ∧
    if i < t.size then ∃ a, Exec P O (state y b 0 (word t.bits i []))
      (ready (t.select i).val a) t'
    else Exec P O (state y b 0 (word t.bits i [])) (state y b t.bits []) t'

def sample (U : Block 3 R) (P : Block 3 Q) := seqBlock U (reject P)

theorem sample_table {t : Table ν} {price : ℝ} (hν : law ν)
    (start : Exec U O (buffer u c []) (state y b t.bits []) s)
    (dec : Decoder P O t y b d)
    (bound : 2*s + drawCost t.bits d ≤ price) :
    Draw (sample U P) O u c ν price := by
  intro z f hf
  let g (i : ℕ) := f (t.select i).val
  let e := ∑ a, ν a * f a.val
  have he : 0 ≤ e := sum_nonneg (fun a _ => mul_nonneg (hν.1 a) (hf a.val))
  have h : decodeSpec P O (masksOut f) y b t.bits d t.size g := by
    intro i hi
    obtain ⟨t',ht,h⟩ := dec i hi
    by_cases hw : i < t.size
    · rw [if_pos hw] at h
      obtain ⟨a,ha⟩ := h
      refine ⟨_,t',ha,ht,?_⟩
      rw [if_pos hw]
      exact ⟨rfl,(t.select i).val,a,rfl,rfl⟩
    · rw [if_neg hw] at h
      refine ⟨_,t',h,ht,?_⟩
      rw [if_neg hw]
  have hw := count_codes t.positive
  have hr := reject_rule (z:=z) hw.1 hw.2.le he (g:=g) (fun _ _ => hf _)
    (t.expectation (fun a => f a.val)) h
  apply ((start z _ (BitsDraw.due_nn z t.bits d he)).seq hr).increase
  unfold BitsDraw.due spend e
  linarith only [mul_le_mul_of_nonneg_right bound (fee_nonneg z)]

end BitsDraw
end
end BasisSampling.Program

-- WalkCounts
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Walk
variable {α : Type} [Fintype α] {μ v ρ : α → ℝ} {W : α → α → ℝ}

def records (a : α → ℕ) (D : ℕ) (v : α → ℝ) :=
  ∀ i, (a i:ℝ) = D * v i

lemma records_sum {a : α → ℕ} {D : ℕ} (h : records a D v) (hv : law v) :
    ∑ i, a i = D := by
  have he : ∑ i, (a i:ℝ) = D := by
    unfold records at h
    simp_rw [h,←mul_sum,hv.2,mul_one]
  exact_mod_cast he

lemma records_le {a : α → ℕ} {D : ℕ} (h : records a D v) (hv : law v) (i : α) :
    a i ≤ D := (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (records_sum h hv)

def walkCounts (B : ℕ) (w : α → α → ℕ) (a : α → ℕ) : ℕ → α → ℕ
  | 0 => a
  | t+1 => fun i => B * walkCounts B w a t i + ∑ j, w j i * walkCounts B w a t j

lemma walk_counts {B D : ℕ} {w : α → α → ℕ} {a : α → ℕ}
    (hw : ∀ i j, (w i j : ℝ) = B * (W i j / μ i)) (ha : records a D v) (t : ℕ) :
    records (walkCounts B w a t) (D*(2*B)^t) (iterate μ W v t) := by
  induction t with
  | zero => simpa [walkCounts,iterate] using ha
  | succ t ih =>
    intro i
    have hu : ∑ j, (w j i:ℝ) * (walkCounts B w a t j : ℝ) =
        B * (↑(D*(2*B)^t : ℕ) : ℝ) * ∑ j, W j i * (iterate μ W v t j / μ j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hw,ih]
      ring
    rw [walkCounts,iterate,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
    simp only [Nat.cast_mul] at hu ⊢
    rw [hu,ih]
    push_cast
    ring

def remaining (M D q : ℕ) (a b : α → ℕ) (i : α) :=
  2^q*D*a i - (2^q-1)*M*b i

lemma remaining_counts {M D q : ℕ} {a b : α → ℕ}
    (ha : records a M μ) (hb : records b D v)
    (hr : law (residual μ v (dyad q))) :
    records (remaining M D q a b) (M*D) (residual μ v (dyad q)) := by
  intro i
  have hq : (1:ℕ) ≤ 2^q := Nat.one_le_two_pow
  have he : (↑(2^q*D*a i : ℕ) : ℝ) - ↑((2^q-1)*M*b i : ℕ)
      = ↑(M*D : ℕ) * residual μ v (dyad q) i := by
    rw [residual,dyad]
    simp only [Nat.cast_mul,Nat.cast_sub hq,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ha i,hb i]
    field_simp
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (M*D)) (hr.1 i)
  rw [←he,sub_nonneg] at hp
  have hle : (2^q-1)*M*b i ≤ 2^q*D*a i := by exact_mod_cast hp
  rw [remaining,Nat.cast_sub hle,he]

def asTable (fallback : α) (xs : List α) (hu : xs.Nodup) (hall : ∀ x, x ∈ xs)
    {a : α → ℕ} {D : ℕ} (hd : 0 < D) (hv : law v) (h : records a D v) : Table v := by
  classical
  have he : (xs.map a).sum = D := by
    rw [←List.sum_toFinset _ hu,show xs.toFinset = univ by ext i; simp [hall i],records_sum h hv]
  exact ⟨xs,fallback,a,hu,hall,he.symm ▸ hd,fun i => by rw [he,h]⟩

lemma size_asTable (fallback : α) (xs : List α) (hu : xs.Nodup) (hall : ∀ x, x ∈ xs)
    {a : α → ℕ} {D : ℕ} (hd : 0 < D) (hv : law v) (h : records a D v) :
    (asTable fallback xs hu hall hd hv h).size = D := by
  classical
  change (xs.map a).sum = D
  rw [←List.sum_toFinset _ hu,show xs.toFinset = univ by ext i; simp [hall i],records_sum h hv]

lemma table_bits {M B D m b d : ℕ} (t : ℕ) (hm : M ≤ 2^m) (hb : B ≤ 2^b)
    (hd : D ≤ 2^d) :
    Nat.clog 2 (M*(D*(2*B)^t)) ≤ m+(d+(1+b)*t) := by
  rw [Nat.clog_le_iff_le_pow (by decide),pow_add,pow_add,pow_mul,pow_add,pow_one]
  exact Nat.mul_le_mul hm (Nat.mul_le_mul hd
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hb) _))

end BitsDraw
end
end BasisSampling.Program

-- TargetCounts
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open scoped Classical
variable {α : Type} [Fintype α] {μ : α → ℝ}

def exceptOne (z : α → ℕ) (i : α) := ∏ j ∈ univ.erase i, z j

lemma omit_prod (z : α → ℕ) (i : α) : z i * exceptOne z i = ∏ j, z j :=
  mul_prod_erase _ _ (mem_univ i)

lemma omit_table {z : α → ℕ} (hm : law μ) (hz : ∀ i, 0 < z i)
    (eq : ∀ i j, (z i : ℝ) * μ i = z j * μ j) :
    records (exceptOne z) (∑ j, exceptOne z j) μ := by
  intro i
  have hc : ∀ j, (exceptOne z i : ℝ)*μ j = exceptOne z j*μ i := by
    intro j
    have hi : (0:ℝ) < z i := by exact_mod_cast hz i
    apply mul_left_cancel₀ hi.ne'
    have h : (z i : ℝ) * exceptOne z i = z j * exceptOne z j := by
      exact_mod_cast (omit_prod z i).trans (omit_prod z j).symm
    rw [←mul_assoc,h,mul_comm (z j:ℝ),mul_assoc,←eq i j]
    ring
  rw [Nat.cast_sum,sum_mul]
  simp_rw [←hc]
  rw [←mul_sum,hm.2,mul_one]

lemma omit_size {z : α → ℕ} {a b : ℕ} (hz : ∀ i, z i ≤ 2^a)
    (h : Fintype.card α ≤ 2^b) :
    ∑ i, exceptOne z i ≤ 2^(b+a*2^b) := by
  have hu : ∀ i, exceptOne z i ≤ 2^(a*2^b) := by
    intro i
    calc
      _ ≤ ∏ _j ∈ univ.erase i, 2^a := prod_le_prod
        (fun _ _ => Nat.zero_le _) (fun j _ => hz j)
      _ ≤ _ := by
        rw [prod_const,←pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ ((card_le_univ _).trans h))
  calc
    _ ≤ ∑ _i : α, 2^(a*2^b) := sum_le_sum (fun i _ => hu i)
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul,pow_add]
      exact Nat.mul_le_mul_right _ h

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def scaled (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :=
  ⌊(denom p:ℝ) * slack I p S⌋₊

lemma scaled_exact (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    (scaled I p S : ℝ) = denom p * slack I p S := by
  obtain ⟨z,hz⟩ := integral_slack I p S
  have hn : (0:ℝ) ≤ z := hz ▸ mul_nonneg (by positivity) (slack_nonneg hm hp S)
  have he : (0:ℤ) ≤ z := by exact_mod_cast hn
  have ht : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg he
  unfold scaled
  rw [hz,←ht,Nat.floor_natCast]

def zprod (σ : Admissible I p r) :=
  ∏ k ∈ free I p r, scaled I p (pre σ.val k)

lemma scaled_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) (k : ℕ) (hk : k ∈ free I p r) :
    0 < slack I p (pre σ.val k) :=
  lt_of_le_of_ne (slack_nonneg hm hp _) (not_tight hr σ.property hk).symm

lemma zprod_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) : 0 < zprod σ := by
  unfold zprod
  apply prod_pos
  intro k hk
  have h : (0:ℝ) < scaled I p (pre σ.val k) := by
    rw [scaled_exact hm hp]
    exact mul_pos (by exact_mod_cast denom_pos p) (scaled_pos hm hp hr σ k hk)
  exact_mod_cast h

lemma zprod_bound (hm : matroid I) (hp : Promised I p)
    (σ : Admissible I p r) : zprod σ ≤ 2^(2*N p^2) := by
  have hs (S : Subsets n) : scaled I p S ≤ 2^(2*N p) := by
    have hd : denom p ≤ 2^N p := (denom_le p).trans
      (Nat.pow_le_pow_right (by decide) (by unfold N; omega))
    have h : (scaled I p S : ℝ) ≤ (2:ℝ)^(2*N p) := by
      rw [scaled_exact hm hp,two_mul,pow_add]
      exact mul_le_mul (by exact_mod_cast hd) ((slack_le hp _).trans (pow_size p))
        (slack_nonneg hm hp _) (by positivity)
    exact_mod_cast h
  calc
    _ ≤ ∏ _k ∈ free I p r, 2^(2*N p) := prod_le_prod
      (fun _ _ => Nat.zero_le _) (fun _ _ => hs _)
    _ ≤ _ := by
      rw [prod_const,←pow_mul,sq,←mul_assoc]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        ((free_le _ _ _).trans (n_le_N p)))

lemma z_weight (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) : (zprod σ:ℝ) * weight I p r σ.val =
      (denom p:ℝ)^(free I p r).card := by
  rw [zprod,weight,if_pos σ.property,Nat.cast_prod,←prod_mul_distrib,←prod_const]
  apply prod_congr rfl
  intro i hi
  rw [scaled_exact hm hp,mul_assoc,mul_inv_cancel₀ (scaled_pos hm hp hr σ i hi).ne',mul_one]

def targetMass (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  ∑ σ : Admissible I p r, exceptOne zprod σ

theorem target_records (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    records (exceptOne zprod) (targetMass I p r) (stationary I p r) := by
  apply omit_table (stationary_law hm hp hr) (zprod_pos hm hp hr)
  intro i j
  unfold stationary orderLaw
  rw [←mul_div_assoc,←mul_div_assoc,z_weight hm hp hr,z_weight hm hp hr]

lemma card_bound (n : ℕ) : Fintype.card (Order n) ≤ 2^(n^2) := by
  change Fintype.card (Equiv.Perm (Fin n)) ≤ _
  rw [Fintype.card_perm,Fintype.card_fin,sq,pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem target_bound (hm : matroid I) (hp : Promised I p) (r : Order n) :
    targetMass I p r ≤ 2^(n^2 + 2*N p^2*2^(n^2)) := by
  apply omit_size (zprod_bound hm hp)
  have h : Fintype.card (Admissible I p r) ≤ Fintype.card (Order n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact h.trans (card_bound n)

end BitsDraw
end
end BasisSampling.Program

-- RepairCounts
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Walk Rare
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def ref (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : Admissible I p r :=
  ⟨r,fun _ _ => rfl⟩
def seed (i : Admissible I p r) : ℕ := if i = ref I p r then 1 else 0
def initial (i : Admissible I p r) : ℝ := seed i

lemma init_law (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    law (initial (I:=I) (p:=p) (r:=r)) := by
  constructor
  · intro i; unfold initial; positivity
  · simp [initial,seed]

lemma mass_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    0 < targetMass I p r := by
  have h : 0 < exceptOne zprod (ref I p r) :=
    prod_pos (fun i _ => zprod_pos hm hp hr i)
  exact lt_of_lt_of_le h (single_le_sum (f:=exceptOne zprod) (fun _ _ => Nat.zero_le _)
    (mem_univ (ref I p r)))

structure Chain (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) where
  W : Admissible I p r → Admissible I p r → ℝ
  φ : ℝ
  flow : Walk.Flow (stationary I p r) W φ
  cut : (inverseGap p : ℝ)⁻¹ ≤ φ
  B : ℕ
  positive : 0 < B
  w : Admissible I p r → Admissible I p r → ℕ
  counts : ∀ i j, (w i j : ℝ) = B * (W i j / stationary I p r i)

namespace Chain
variable (c : Chain I p r)

def approx (q : ℕ) := iterate (stationary I p r) c.W initial (stepsNeeded p q)
def repair (q : ℕ) := residual (stationary I p r) (c.approx q) (dyad q)
def common (q : ℕ) := 1*(2*c.B)^(stepsNeeded p q)
def size (q : ℕ) := targetMass I p r * c.common q
def weights (q : ℕ) :=
  remaining (targetMass I p r) (c.common q) q (exceptOne zprod)
    (walkCounts c.B c.w seed (stepsNeeded p q))

lemma repair_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    law (c.repair q) :=
  (order_correction hm hp hr c.flow c.cut (init_law I p r) q).2.1

theorem repair_records (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    records (c.weights q) (c.size q) (c.repair q) := by
  have h : records seed 1 (initial (I:=I) (p:=p) (r:=r)) := by
    intro i; simp [initial]
  exact remaining_counts (target_records hm hp hr) (walk_counts c.counts h _)
    (c.repair_law hm hp hr q)

lemma repair_sum (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    ∑ i, c.weights q i = c.size q :=
  records_sum (c.repair_records hm hp hr q) (c.repair_law hm hp hr q)

lemma size_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    0 < c.size q :=
  Nat.mul_pos (mass_pos hm hp hr) (by have := c.positive; unfold common; positivity)

def table (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ)
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs) :
    Table (c.repair q) :=
  asTable (ref I p r) xs hu hall (c.size_pos hm hp hr q)
    (c.repair_law hm hp hr q) (c.repair_records hm hp hr q)

theorem repair_bits (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ)
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs)
    {b : ℕ} (hb : c.B ≤ 2^b) :
    (c.table hm hp hr q xs hu hall).bits ≤
      n^2 + 2*N p^2*2^(n^2) + (1+b)*stepsNeeded p q := by
  unfold Table.bits table
  rw [size_asTable]
  unfold size common
  simpa only [zero_add] using table_bits (stepsNeeded p q) (target_bound hm hp r) hb
    (by decide : (1:ℕ) ≤ 2^0)

end Chain
end BitsDraw
end
end BasisSampling.Program

-- RepairProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Rare
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q R S : Type}

def Installed (U : Block 3 R) (P : Block 3 Q) (O : Oracle) (x : Bits)
    {ν : Admissible I p r → ℝ} (t : Table ν) (cost : ℝ) :=
  ∃ (y : Bits) (b : Bool) (s d : ℕ),
    Exec U O (buffer x false []) (state y b t.bits []) s ∧
    Decoder P O t y b d ∧ 2*s + drawCost t.bits d ≤ cost

def Data (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n)
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :=
  ∃ (c : Chain I p r) (xs : List (Admissible I p r)) (hu : xs.Nodup)
    (hall : ∀ i, i ∈ xs),
    let x := encode p
    let q := precise x
    Draw A (ask I) x false (c.approx q) (poly a b x.length) ∧
    Installed U P (ask I) x (c.table hm hp hr q xs hu hall) (costly a b K x.length)

theorem data_branches {A : Block 3 S} {U : Block 3 R} {P : Block 3 Q}
    {a b K : ℕ} {hm : matroid I} {hp : Promised I p} {hr : MaxChain I p r}
    (h : Data A U P a b K I p r hm hp hr) :
    Branches A (sample U P) a b K I p r := by
  obtain ⟨c,xs,hu,hall,h⟩ := h
  obtain ⟨ha,y,z,s,d,hU,hP,hc⟩ := h
  exact ⟨c.W,c.φ,initial,c.flow,c.cut,init_law I p r,ha,
    sample_table (c.repair_law hm hp hr _) hU hP hc⟩

theorem reduce_to_data [Fintype Q] [Fintype R] [Fintype S]
    (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p),
      ∃ (r : Order n) (hr : MaxChain I p r), Data A U P a b K I p r hm hp hr) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_branches A (sample U P) a b K
  intro n hn I p hm hp
  obtain ⟨r,hr,hg⟩ := h n hn I p hm hp
  exact ⟨r,hr,data_branches hg⟩

end BitsDraw
end
end BasisSampling.Program

-- BlockCut
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ} {K : ℕ}

def Binary (f : α → ℝ) := ∀ i, f i = 0 ∨ f i = 1

def independent (μ : α → ℝ) (i j : α) := μ i * μ j

lemma complement (f : α → ℝ) (W : α → α → ℝ) :
    tv W (fun i => 1-f i) = tv W f := by
  unfold tv
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show (1-f i)-(1-f j)=f j-f i by ring,abs_sub_comm]

lemma mass_comp (h : law μ) (f : α → ℝ) :
    mass μ (fun i => 1-f i) = 1 - mass μ f := by
  simp only [mass,mul_sub,mul_one,sum_sub_distrib,h.2]

lemma disagree (h : law μ) {f : α → ℝ} (hf : Binary f) :
    tv (independent μ) f = 2 * mass μ f * (1-mass μ f) := by
  have he (i j : α) : independent μ i j * |f i - f j| =
      μ i*f i * (μ j*(1-f j)) + μ i*(1-f i) * (μ j*f j) := by
    unfold independent
    rcases hf i with hi|hi <;> rcases hf j with hj|hj <;> rw [hi,hj] <;> norm_num
  have hc : ∑ i, μ i * (1-f i) = 1 - ∑ i, μ i * f i := mass_comp h f
  unfold tv mass
  simp_rw [he,sum_add_distrib,←mul_sum,←sum_mul,hc]
  ring

omit [Fintype α] in
lemma flag_binary (S : Finset α) : Binary (flag S) := by
  intro i
  simp only [flag]
  split <;> simp

lemma binary_cut (hw : Flow μ W φ) {f : α → ℝ} (hf : Binary f)
    (hs : mass μ f ≤ 1/2) : 4*φ*mass μ f ≤ tv W f := by
  let S := univ.filter (fun i => f i = 1)
  have he : f = flag S := by
    funext i
    rcases hf i with e|e <;> simp [flag,S,e]
  rw [he,mass_flag] at hs ⊢
  exact hw.cut S hs

lemma cut_pair (hw : Flow μ W φ) {f : α → ℝ} (hf : Binary f) :
    2 * φ * tv (independent μ) f ≤ tv W f := by
  have ht := hw.lower
  by_cases hs : mass μ f ≤ 1/2
  · have hh := binary_cut hw hf hs
    rw [disagree hw.prob hf]
    nlinarith only [hh,mul_nonneg ht.le (sq_nonneg (mass μ f))]
  · have hc : Binary (fun i => 1-f i) := by
      intro i
      rcases hf i with e|e <;> simp [e]
    have hh := binary_cut hw hc (by rw [mass_comp hw.prob]; linarith)
    rw [complement,mass_comp hw.prob] at hh
    rw [disagree hw.prob hf]
    nlinarith only [hh,mul_nonneg ht.le (sq_nonneg (1-mass μ f))]

structure Bound (μ : α → ℝ) (W : α → α → ℝ) (K : ℕ) : Prop where
  prob : law μ
  pos : ∀ i, 0 < μ i
  nn : ∀ i j, 0 ≤ W i j
  sym : ∀ i j, W i j = W j i
  row : ∀ i, ∑ j, W i j = μ i
  positive : 0 < K
  cross : ∀ f, Binary f → 2*tv (independent μ) f ≤ (K:ℝ)*tv W f

lemma from_flow (hw : Flow μ W φ) (hk : 0 < K) (hp : (K:ℝ)⁻¹ ≤ φ) :
    Bound μ W K := by
  refine ⟨hw.prob,hw.pos,hw.nn,hw.sym,hw.row,hk,?_⟩
  intro f hf
  have ht : 0 ≤ tv (independent μ) f := sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw.prob.1 i) (hw.prob.1 j)) (abs_nonneg _)
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hh : 1 ≤ φ*K := (inv_le_iff_one_le_mul₀ hk').mp hp
  nlinarith only [mul_le_mul_of_nonneg_right hh ht,
    mul_le_mul_of_nonneg_left (cut_pair hw hf) hk'.le]

lemma to_flow (h : Bound μ W K) : Flow μ W (2*(K:ℝ))⁻¹ := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast h.positive
  have ht : (0:ℝ) < K := by linarith
  refine ⟨h.prob,h.pos,h.nn,h.sym,h.row,by positivity,inv_le_one_of_one_le₀ (by linarith),?_⟩
  intro S hs
  have g := h.cross (flag S) (flag_binary S)
  rw [disagree h.prob (flag_binary S),mass_flag] at g
  have hn := sum_nonneg (s:=S) (fun i _ => h.prob.1 i)
  field_simp
  nlinarith only [g,mul_le_mul_of_nonneg_right hs hn]

end Tensor
end
end BasisSampling.Walk

-- Hybrid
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

-- TensorFlow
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

-- TensorCounts
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} {W : α → α → ℝ} {V : β → β → ℝ} {K L : ℕ}

def unionCount (A B K L : ℕ) (u : α → α → ℕ) (v : β → β → ℕ) (i j : α × β) : ℕ :=
  (if i.2 = j.2 then K*B*u i.1 j.1 else 0) +
  (if i.1 = j.1 then L*A*v i.2 j.2 else 0)

def unionDen (A B K L : ℕ) := (K+L)*A*B

lemma union_counts (h : Bound μ W K) (g : Bound ν V L)
    {A B : ℕ} {u : α → α → ℕ} {v : β → β → ℕ}
    (hu : ∀ i j, (u i j:ℝ) = A*(W i j / μ i))
    (hv : ∀ i j, (v i j:ℝ) = B*(V i j / ν i)) (i j : α × β) :
    (unionCount A B K L u v i j : ℝ) = unionDen A B K L *
      (sweep μ ν W V K L i j / joint μ ν i) := by
  have hp := h.pos i.1
  have hq := g.pos i.2
  have hk := h.positive
  have hl := g.positive
  have hs : (0:ℝ) < (K:ℝ)+L := by positivity
  unfold unionCount unionDen sweep left right joint
  split_ifs <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero,hu,hv] <;>
    field_simp <;> ring

lemma union_limit (m n : ℕ) (h : K ≤ 65536*m^3) (g : L ≤ 65536*n^3) :
    K+L ≤ 65536*(m+n)^3 := by
  nlinarith only [h,g,Nat.zero_le (m^2*n),Nat.zero_le (m*n^2)]

def rename (e : α ≃ β) (W : β → β → ℝ) (i j : α) := W (e i) (e j)

lemma renamed_tv (e : α ≃ β) (V : β → β → ℝ) (f : α → ℝ) :
    tv (rename e V) f = tv V (fun b => f (e.symm b)) := by
  unfold tv rename
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  simp

lemma relabel (e : α ≃ β) (he : ∀ i, μ i = ν (e i)) (h : Bound ν V K) :
    Bound μ (rename e V) K := by
  have hm : law μ := by
    refine ⟨fun i => (he i).symm ▸ h.prob.1 (e i),?_⟩
    exact (Fintype.sum_equiv e _ _ he).trans h.prob.2
  refine ⟨hm,fun i => by rw [he]; exact h.pos _,fun _ _ => h.nn _ _,
    fun _ _ => h.sym _ _,?_,h.positive,?_⟩
  · intro i
    rw [he,←h.row]
    exact Fintype.sum_equiv e _ _ (fun j => rfl)
  · intro f hf
    have hu : independent μ = rename e (independent ν) := by
      funext i j
      simp only [rename,independent,he]
    rw [hu,renamed_tv,renamed_tv]
    exact h.cross _ (fun b => hf _)

lemma gap_bound {n : ℕ} (p : Fin n → ℚ) (hk : K ≤ 65536 * n^3) (hpos : 0 < K) :
    (Program.inverseGap p : ℝ)⁻¹ ≤ (2*(K:ℝ))⁻¹ := by
  apply inv_anti₀ (by positivity)
  have h : 2*n ≤ Program.N p := by
    have he := Program.Rare.dimension_le p
    unfold Program.N
    omega
  have hh : 2*K ≤ Program.inverseGap p := by
    unfold Program.inverseGap
    nlinarith only [hk, Nat.pow_le_pow_left h 3,Nat.zero_le (n^3)]
  exact_mod_cast hh

end Tensor
end
end BasisSampling.Walk

-- BlockTree
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} {W : α → α → ℝ} {V : β → β → ℝ} {K L : ℕ}

structure Block (μ : α → ℝ) (m : ℕ) where
  W : α → α → ℝ
  K : ℕ
  cut : Bound μ W K
  small : K ≤ 65536*m^3
  A : ℕ
  positive : 0 < A
  u : α → α → ℕ
  counts : ∀ i j, (u i j:ℝ) = A*(W i j / μ i)

namespace Block
variable {m n : ℕ}

def join (c : Block μ m) (d : Block ν n) : Block (joint μ ν) (m+n) where
  W := sweep μ ν c.W d.W c.K d.K
  K := c.K+d.K
  cut := tensorize c.cut d.cut
  small := union_limit m n c.small d.small
  A := unionDen c.A d.A c.K d.K
  positive := Nat.mul_pos
    (Nat.mul_pos (Nat.add_pos_left c.cut.positive _) c.positive) d.positive
  u := unionCount c.A d.A c.K d.K c.u d.u
  counts := union_counts c.cut d.cut c.counts d.counts

def relabeling (e : α ≃ β) (he : ∀ i, μ i = ν (e i)) (c : Block ν n) :
    Block μ n where
  W := rename e c.W
  K := c.K
  cut := relabel e he c.cut
  small := c.small
  A := c.A
  positive := c.positive
  u := fun i j => c.u (e i) (e j)
  counts := by intro i j; rw [c.counts,he]; rfl

def singleton [Unique α] : Block (fun _ : α => 1) 1 where
  W := fun _ _ => 1
  K := 1
  cut := by
    refine ⟨⟨fun _ => zero_le_one,by simp⟩,fun _ => zero_lt_one,
      fun _ _ => zero_le_one,fun _ _ => rfl,fun _ => by simp,by decide,?_⟩
    intro f _
    simp [tv,independent]
  small := by decide
  A := 1
  positive := by decide
  u := fun _ _ => 1
  counts := by simp

open Program in
def full {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    (c : Block (stationary I p r) n) : BitsDraw.Chain I p r where
  W := c.W
  φ := (2*(c.K:ℝ))⁻¹
  flow := to_flow c.cut
  cut := gap_bound p c.small c.cut.positive
  B := c.A
  positive := c.positive
  w := c.u
  counts := c.counts

theorem join_bits (c : Block μ m) (d : Block ν n)
    {a b k : ℕ} (ha : c.A ≤ 2^a) (hb : d.A ≤ 2^b)
    (hk : 65536*(m+n)^3 ≤ 2^k) : (c.join d).A ≤ 2^(k+a+b) := by
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul ((union_limit m n c.small d.small).trans hk) ha) hb
end Block

end Tensor
end
end BasisSampling.Walk

-- Splice
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pieces
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {a b k : ℕ}

lemma side (σ : Admissible I p r) (hk : k ∈ tight I p r) (i : Fin n) :
    (σ.val i).val < k ↔ (r i).val < k := by
  rw [←mem_pre,σ.property k hk,mem_pre]

def cutAt (r σ τ : Order n) (k : ℕ) (i : Fin n) :=
  if (r i).val < k then σ i else τ i

lemma inj (σ τ : Admissible I p r) (hk : k ∈ tight I p r) :
    Function.Injective (cutAt r σ.val τ.val k) := by
  intro i j h
  unfold cutAt at h
  split_ifs at h with hi hj hj
  · exact σ.val.injective h
  · exact (hj ((side τ hk j).mp (h ▸ (side σ hk i).mpr hi))).elim
  · exact (hi ((side τ hk i).mp (h.symm ▸ (side σ hk j).mpr hj))).elim
  · exact τ.val.injective h

def splice (hk : k ∈ tight I p r) (σ τ : Admissible I p r) : Order n :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj σ τ hk))

lemma value (hk : k ∈ tight I p r) (σ τ : Admissible I p r) (i : Fin n) :
    splice hk σ τ i = if (r i).val < k then σ.val i else τ.val i := rfl

lemma small (hk : k ∈ tight I p r) (σ τ : Admissible I p r) {l : ℕ} (h : l ≤ k) :
    pre (splice hk σ τ) l = pre σ.val l := by
  ext i
  rw [mem_pre,mem_pre,value]
  split
  · rfl
  · have u := side σ hk i
    have v := side τ hk i
    omega

lemma large (hk : k ∈ tight I p r) (σ τ : Admissible I p r) {l : ℕ} (h : k ≤ l) :
    pre (splice hk σ τ) l = pre τ.val l := by
  ext i
  rw [mem_pre,mem_pre,value]
  split
  · have u := side σ hk i
    have v := side τ hk i
    omega
  · rfl

def merge (hk : k ∈ tight I p r) (σ τ : Admissible I p r) : Admissible I p r :=
  ⟨splice hk σ τ, by
    intro l hl
    rcases le_total l k with e|e
    · exact (small hk σ τ e).trans (σ.property l hl)
    · exact (large hk σ τ e).trans (τ.property l hl)⟩

abbrev Segment (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :=
  {σ : Admissible I p r // ∀ i, (r i).val < a ∨ b ≤ (r i).val → σ.val i = r i}

def front (hk : k ∈ tight I p r) (σ : Segment I p r a b) : Segment I p r a k :=
  ⟨merge hk σ.val (BitsDraw.ref I p r),by
    intro i hi
    rw [show (merge hk _ _).val i = _ from value hk σ.val (BitsDraw.ref I p r) i]
    split
    · exact σ.property i (Or.inl (by omega))
    · rfl⟩

def back (hk : k ∈ tight I p r) (σ : Segment I p r a b) : Segment I p r k b :=
  ⟨merge hk (BitsDraw.ref I p r) σ.val,by
    intro i hi
    rw [show (merge hk _ _).val i = _ from value hk (BitsDraw.ref I p r) σ.val i]
    split
    · rfl
    · exact σ.property i (Or.inr (by omega))⟩

def combine (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r) (u : Segment I p r a k) (v : Segment I p r k b) :
    Segment I p r a b :=
  ⟨merge hk u.val v.val,by
    intro i hi
    rw [show (merge hk _ _).val i = _ from value hk u.val v.val i]
    split
    · exact u.property i (by omega)
    · exact v.property i (by omega)⟩

def splitAt (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r) :
    Segment I p r a b ≃ Segment I p r a k × Segment I p r k b where
  toFun σ := (front hk σ,back hk σ)
  invFun x := combine ha hb hk x.1 x.2
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change splice hk (front hk σ).val (back hk σ).val i = σ.val.val i
    rw [value]
    by_cases h : (r i).val < k
    · rw [if_pos h]
      exact (value hk _ _ i).trans (if_pos h)
    · rw [if_neg h]
      exact (value hk _ _ i).trans (if_neg h)
  right_inv x := by
    rcases x with ⟨u,v⟩
    refine Prod.ext ?_ ?_ <;> apply Subtype.ext <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i
    · change splice hk (combine ha hb hk u v).val (BitsDraw.ref I p r) i = u.val.val i
      rw [value]
      by_cases h : (r i).val < k
      · rw [if_pos h]
        exact (value hk _ _ i).trans (if_pos h)
      · rw [if_neg h]
        exact (u.property i (Or.inr (by omega))).symm
    · change splice hk (BitsDraw.ref I p r) (combine ha hb hk u v).val i = v.val.val i
      rw [value]
      by_cases h : (r i).val < k
      · rw [if_pos h]
        exact (v.property i (Or.inl h)).symm
      · rw [if_neg h]
        exact (value hk _ _ i).trans (if_neg h)

end Pieces
end
end BasisSampling.Program

-- BlockLaw
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pieces
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {a b k : ℕ}
open Walk.Tensor

def indices (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :=
  (free I p r).filter (fun j => a ≤ j ∧ j < b)

def raw (σ : Segment I p r a b) :=
  ∏ j ∈ indices I p r a b, (slack I p (pre σ.val.val j))⁻¹

def partLaw (σ : Segment I p r a b) :=
  raw σ / ∑ τ : Segment I p r a b, raw τ

lemma raw_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Segment I p r a b) : 0 < raw σ := by
  apply prod_pos
  intro j hj
  exact inv_pos.mpr (BitsDraw.scaled_pos hm hp hr σ.val j (mem_filter.mp hj).1)

lemma raw_split (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r)
    (σ : Segment I p r a b) : raw σ = raw (front hk σ)*raw (back hk σ) := by
  have he : indices I p r a b = indices I p r a k ∪ indices I p r k b := by
    ext j
    by_cases hj : j ∈ free I p r
    · simp only [indices,mem_filter,mem_union,hj,true_and]
      omega
    · simp [indices,hj]
  have hd : Disjoint (indices I p r a k) (indices I p r k b) := by
    apply disjoint_left.mpr
    intro j hj gj
    exact (not_lt.mpr (mem_filter.mp gj).2.1) (mem_filter.mp hj).2.2
  unfold raw
  rw [he,prod_union hd]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have hu := small hk σ.val (BitsDraw.ref I p r) (mem_filter.mp hj).2.2.le
    change pre (front hk σ).val.val j = _ at hu
    rw [hu]
  · apply prod_congr rfl
    intro j hj
    have hu := large hk (BitsDraw.ref I p r) σ.val (mem_filter.mp hj).2.1
    change pre (back hk σ).val.val j = _ at hu
    rw [hu]

lemma partition_split (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r) :
    (∑ σ : Segment I p r a b, raw σ) =
      (∑ u : Segment I p r a k, raw u)*(∑ v : Segment I p r k b, raw v) := by
  let e := splitAt ha hb hk
  let g (x : Segment I p r a k × Segment I p r k b) := raw x.1*raw x.2
  have h : (∑ σ, raw σ) = ∑ x, g x :=
    Fintype.sum_equiv e raw g (raw_split ha hb hk)
  rw [h,Fintype.sum_prod_type,sum_mul]
  simp only [g,mul_sum]

theorem independent_parts (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r)
    (σ : Segment I p r a b) :
    partLaw σ = joint partLaw partLaw (splitAt ha hb hk σ) := by
  change partLaw σ = partLaw (front hk σ)*partLaw (back hk σ)
  unfold partLaw
  rw [raw_split ha hb hk,partition_split ha hb hk,div_mul_div_comm]

def whole (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Admissible I p r ≃ Segment I p r 0 n where
  toFun σ := ⟨σ,fun i hi => by omega⟩
  invFun σ := σ.val
  left_inv _ := rfl
  right_inv _ := rfl

lemma end_tight (hm : matroid I) (hp : Promised I p) (r : Order n) :
    n ∈ tight I p r := by
  simp [tight,slack_full hm hp]

lemma whole_raw (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r) :
    raw (whole I p r σ) = weight I p r σ.val := by
  have he : indices I p r 0 n = free I p r := by
    apply filter_true_of_mem
    intro j hj
    obtain ⟨h,h'⟩ := mem_sdiff.mp hj
    have hu := mem_range.mp h
    have hn : j ≠ n := fun e => h' (e.symm ▸ end_tight hm hp r)
    omega
  rw [raw,he,weight,if_pos σ.property]
  rfl

theorem whole_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) :
    stationary I p r σ = partLaw (whole I p r σ) := by
  let Z := ∑ τ, weight I p r τ
  have hz : 0 < Z := partition_pos hm hp hr
  have he : (∑ τ : Segment I p r 0 n, raw τ) = Z := by
    rw [←(whole I p r).sum_comp raw]
    have hu : ∀ τ : Admissible I p r, raw (whole I p r τ) = stationary I p r τ * Z := by
      intro τ
      rw [whole_raw hm hp,stationary,orderLaw]
      exact (div_mul_cancel₀ _ hz.ne').symm
    simp_rw [hu,←sum_mul,(stationary_law hm hp hr).2,one_mul]
  rw [partLaw,whole_raw hm hp,he]
  rfl

end Pieces
end
end BasisSampling.Program

-- BlockAssembly
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pieces
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {a b k : ℕ}
open Walk.Tensor

def base (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :
    Segment I p r a b := ⟨BitsDraw.ref I p r,fun _ _ => rfl⟩

lemma one_eq (ha : a ∈ tight I p r) (hb : b ∈ tight I p r) (he : b = a+1)
    (σ : Segment I p r a b) : σ = base I p r a b := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change σ.val.val i = r i
  by_cases h : (r i).val < a ∨ b ≤ (r i).val
  · exact σ.property i h
  · have u := side σ.val ha i
    have v := side σ.val hb i
    apply Fin.ext
    omega

lemma one (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (ha : a ∈ tight I p r) (hb : b ∈ tight I p r) (he : b = a+1) :
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a)) := by
  let _ : Unique (Segment I p r a b) := ⟨⟨base I p r a b⟩,one_eq ha hb he⟩
  have h : (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) = fun _ => 1 := by
    funext σ
    unfold partLaw
    rw [Fintype.sum_unique,Subsingleton.elim σ default,div_self (raw_pos hm hp hr _).ne']
  rw [h,show b-a=1 by omega]
  exact ⟨Walk.Tensor.Block.singleton⟩

lemma together (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r)
    (u : Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=k)) (k-a)))
    (v : Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=k) (b:=b)) (b-k))) :
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a)) := by
  obtain ⟨u⟩ := u
  obtain ⟨v⟩ := v
  rw [show b-a = k-a+(b-k) by omega]
  exact ⟨Walk.Tensor.Block.relabeling (splitAt ha hb hk) (independent_parts ha hb hk) (u.join v)⟩

def Strict (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :=
  ∀ k, a < k → k < b → k ∉ tight I p r

def LocalWalks (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  ∀ a b, a ∈ tight I p r → b ∈ tight I p r → a+2 ≤ b → Strict I p r a b →
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a))

lemma assemble (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hw : LocalWalks I p r) (m : ℕ) (ha : a ∈ tight I p r) (hb : b ∈ tight I p r)
    (hab : a < b) (hle : b-a ≤ m) :
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a)) := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    by_cases he : b = a+1
    · exact one hm hp hr ha hb he
    by_cases hs : Strict I p r a b
    · exact hw _ _ ha hb (by omega) hs
    unfold Strict at hs
    push Not at hs
    obtain ⟨k,hk,hk',ht⟩ := hs
    exact together hk.le hk'.le ht (ih ha ht hk (by omega)) (ih ht hb hk' (by omega))

theorem global_chain (hn : 1 ≤ n) (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hw : LocalWalks I p r) : Nonempty (BitsDraw.Chain I p r) := by
  have h := assemble hm hp hr hw n (a:=0) (by simp [tight]) (end_tight hm hp r)
    hn (by omega)
  rw [Nat.sub_zero] at h
  obtain ⟨c⟩ := h
  exact ⟨(Walk.Tensor.Block.relabeling (whole I p r) (whole_law hm hp hr) c).full⟩

end Pieces
end
end BasisSampling.Program

-- GapModel
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

abbrev Axis (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  {j : ℕ // j ∈ free I p r}
abbrev Vector (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Axis I p r → ℝ
abbrev Score (n : ℕ) := Fin n → ℝ

def Flat (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (c : Score n) :=
  ∀ k ∈ tight I p r, ∑ i ∈ pre r k, c i = 0

def pos (σ : Order n) (y : Score n) (k : ℕ) :=
  if h : k < n then y (σ.symm ⟨k,h⟩) else 0
def diff (σ : Order n) (y : Score n) (k : ℕ) :=
  pos σ y (k-1) - pos σ y k

def pairing (c y : Score n) := ∑ i, c i * y i
def prefixSum (σ : Order n) (c : Score n) (k : ℕ) := ∑ i ∈ pre σ k, c i

lemma sum_parts (f y : ℕ → ℝ) (hf : f 0 = 0) (hy : y n = 0) :
    (∑ k ∈ range n, (f (k+1)-f k)*y k) =
      ∑ k ∈ range (n+1), f k * (y (k-1)-y k) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  conv_rhs =>
    lhs
    rw [sum_range_succ']
  conv_rhs =>
    rhs
    rw [sum_range_succ]
  simp [hf,hy]

lemma increment (σ : Order n) (c : Score n) (k : Fin n) :
    prefixSum σ c (k.val+1) - prefixSum σ c k.val = c (σ.symm k) := by
  have he := pre_step σ (σ.symm k)
  rw [Equiv.apply_symm_apply] at he
  rw [prefixSum,prefixSum,he,sum_insert (by simp)]
  ring

lemma by_parts (σ : Order n) (c y : Score n) :
    pairing c y = ∑ k ∈ range (n+1), prefixSum σ c k * diff σ y k := by
  have h := sum_parts (n:=n) (prefixSum σ c) (pos σ y)
    (by simp [prefixSum]) (by simp [pos])
  unfold diff
  rw [←h,←Fin.sum_univ_eq_sum_range]
  unfold pairing
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  rw [increment,pos,dif_pos (σ i).isLt,Equiv.symm_apply_apply]

def col (σ : Admissible I p r) (c : Score n) (j : Axis I p r) := prefixSum σ.val c j.val
def gaps (σ : Admissible I p r) (y : Score n) (j : Axis I p r) := diff σ.val y j.val
def eval (σ : Admissible I p r) (c : Score n) (x : Vector I p r) :=
  ∑ j : Axis I p r, col σ c j * x j

theorem flat_eval {c : Score n} (hc : Flat I p r c) (σ : Admissible I p r) (y : Score n) :
    pairing c y = eval σ c (gaps σ y) := by
  rw [by_parts σ.val]
  let S := free I p r
  let f (k : ℕ) := prefixSum σ.val c k * diff σ.val y k
  have h : ∀ i, i ∈ S ↔ i ∈ free I p r := fun _ => Iff.rfl
  change _ = ∑ j : Axis I p r, f j.val
  rw [←sum_subtype S h f]
  symm
  apply sum_subset sdiff_subset
  intro k hk he
  have ht : k ∈ tight I p r := by
    by_contra ht
    exact he (mem_sdiff.mpr ⟨hk,ht⟩)
  unfold f prefixSum
  rw [σ.property k ht,hc k ht,zero_mul]

def score (σ : Admissible I p r) (x : Vector I p r) (i : Fin n) :=
  ∑ j : Axis I p r, if i ∈ pre σ.val j.val then x j else 0

lemma evaluate (σ : Admissible I p r) (x : Vector I p r) (c : Score n) :
    pairing c (score σ x) = eval σ c x := by
  unfold pairing score eval col prefixSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [pre,sum_mul,sum_filter]

theorem invariant {c : Score n} (hc : Flat I p r c) (σ : Admissible I p r)
    (y : Score n) : pairing c (score σ (gaps σ y)) = pairing c y := by
  rw [evaluate,←flat_eval hc]

end Polar
end
end BasisSampling.Program

-- Coordinates
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

theorem bounds (hm : matroid I) (hp : Promised I p) (j : Axis I p r) :
    0 < j.val ∧ j.val < n := by
  obtain ⟨hl,ht⟩ := mem_sdiff.mp j.property
  have hn := mem_range.mp hl
  have h₀ : j.val ≠ 0 := by
    intro e
    apply ht
    simp [e,tight]
  have h₁ : j.val ≠ n := fun e => ht (e.symm ▸ Pieces.end_tight hm hp r)
  omega

def atom (σ : Order n) (k : ℕ) (i : Fin n) : ℝ :=
  if (σ i).val = k then 1 else 0
def slope (σ : Admissible I p r) (j : Axis I p r) (i : Fin n) :=
  atom σ.val (j.val-1) i - atom σ.val j.val i

lemma atom_eq (σ : Order n) (k : ℕ) (h : k<n) (i : Fin n) :
    atom σ k i = if σ.symm ⟨k,h⟩ = i then 1 else 0 := by
  unfold atom
  simp only [Equiv.symm_apply_eq]
  simp [Fin.ext_iff,eq_comm]

lemma atom_pairing (σ : Order n) (k : ℕ) (h : k<n) (y : Score n) :
    pairing (atom σ k) y = pos σ y k := by
  unfold pairing pos
  simp [atom_eq σ k h,h]

lemma slope_value (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (j : Axis I p r) (y : Score n) : pairing (slope σ j) y = gaps σ y j := by
  have h := bounds hm hp j
  have he : pairing (slope σ j) y =
      pairing (atom σ.val (j.val-1)) y - pairing (atom σ.val j.val) y := by
    simp [pairing,slope,sub_mul,sum_sub_distrib]
  rw [he,atom_pairing _ _ (by omega),atom_pairing _ _ h.2]
  rfl

lemma atom_sum (σ : Order n) (j k : ℕ) (h : j<n) :
    prefixSum σ (atom σ j) k = if j<k then 1 else 0 := by
  simp [prefixSum,atom_eq σ j h]

lemma slope_sum (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (j : Axis I p r) (k : ℕ) :
    prefixSum σ.val (slope σ j) k = if j.val = k then 1 else 0 := by
  have h := bounds hm hp j
  have he : prefixSum σ.val (slope σ j) k =
      prefixSum σ.val (atom σ.val (j.val-1)) k - prefixSum σ.val (atom σ.val j.val) k := by
    simp [prefixSum,slope,sum_sub_distrib]
  rw [he,atom_sum _ _ _ (by omega),atom_sum _ _ _ h.2]
  split_ifs <;> first | omega | norm_num

lemma slope_flat (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (j : Axis I p r) : Flat I p r (slope σ j) := by
  intro k hk
  rw [←σ.property k hk]
  change prefixSum σ.val (slope σ j) k = 0
  rw [slope_sum hm hp,if_neg]
  exact fun e => (mem_sdiff.mp j.property).2 (e.symm ▸ hk)

theorem restore (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (x : Vector I p r) : gaps σ (score σ x) = x := by
  funext j
  rw [←slope_value hm hp,evaluate]
  simp [eval,col,slope_sum hm hp]

theorem through (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (y : Score n) : gaps σ (score τ (gaps τ y)) = gaps σ y := by
  funext j
  rw [←slope_value hm hp,←slope_value hm hp,invariant (slope_flat hm hp _ _)]

def transform (σ τ : Admissible I p r) : Matrix (Axis I p r) (Axis I p r) ℝ :=
  Matrix.of (fun i j => col τ (slope σ i) j)

lemma coordinates (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (x : Vector I p r) : (transform σ τ).mulVec x = gaps σ (score τ x) := by
  funext j
  rw [←slope_value hm hp,evaluate]
  rfl

theorem inverse (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r) :
    transform σ τ * transform τ σ = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,coordinates hm hp,coordinates hm hp,
    through hm hp,restore hm hp,Matrix.one_mulVec]

end Polar
end
end BasisSampling.Program

-- CellDet
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def intTransform (σ τ : Admissible I p r) : Matrix (Axis I p r) (Axis I p r) ℤ :=
  Matrix.of (fun i j => ∑ z ∈ pre τ.val j.val,
    ((if (σ.val z).val = i.val-1 then (1:ℤ) else 0) -
      (if (σ.val z).val = i.val then (1:ℤ) else 0)))

lemma int_map (σ τ : Admissible I p r) :
    (Int.castRingHom ℝ).mapMatrix (intTransform σ τ) = transform σ τ := by
  ext i j
  change ((intTransform σ τ i j : ℤ) : ℝ) = col τ (slope σ i) j
  simp [intTransform,col,prefixSum,slope,atom]

lemma det_map (σ τ : Admissible I p r) :
    ((intTransform σ τ).det:ℝ) = (transform σ τ).det := by
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det,int_map]

theorem unimodular (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r) :
    |(transform σ τ).det| = 1 := by
  have he : (intTransform σ τ).det * (intTransform τ σ).det = 1 := by
    have hu : ((intTransform σ τ).det:ℝ) * (intTransform τ σ).det = 1 := by
      rw [det_map,det_map,←Matrix.det_mul,inverse hm hp,Matrix.det_one]
    exact_mod_cast hu
  rw [←det_map]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with h|h <;> simp [h]

def length (σ : Admissible I p r) (j : Axis I p r) :=
  (slack I p (pre σ.val j.val))⁻¹
def cellMap (σ τ : Admissible I p r) :=
  transform τ σ * Matrix.diagonal (length σ)

lemma det_scale (σ : Admissible I p r) :
    (Matrix.diagonal (length σ)).det = weight I p r σ.val := by
  rw [Matrix.det_diagonal,weight,if_pos σ.property]
  let S := free I p r
  let f (j : ℕ) := (slack I p (pre σ.val j))⁻¹
  have h : ∀ i, i ∈ S ↔ i ∈ free I p r := fun _ => Iff.rfl
  exact (prod_subtype S h f).symm

theorem jacobian (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) :
    |(cellMap σ τ).det| = weight I p r σ.val := by
  rw [cellMap,Matrix.det_mul,abs_mul,unimodular hm hp,one_mul,det_scale,
    abs_of_pos (weight_pos hm hp hr σ.property)]

end Polar
end
end BasisSampling.Program

-- PolarSupport
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def normal (σ : Admissible I p r) (i : Fin n) :=
  (if i ∈ chosen I σ.val then (1:ℝ) else 0) - (p i:ℝ)

lemma normal_sum (σ : Admissible I p r) (τ : Order n) (k : ℕ) :
    prefixSum τ (normal σ) k = ((chosen I σ.val ∩ pre τ k).card : ℝ) -
      ∑ i ∈ pre τ k, (p i:ℝ) := by
  unfold prefixSum normal
  rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : (pre τ k).filter (fun i => i ∈ chosen I σ.val) = chosen I σ.val ∩ pre τ k := by
    ext i
    simp [and_comm]
  rw [h]

lemma greedy_eq (hm : matroid I) (σ : Admissible I p r) (k : ℕ) (hk : k ≤ n) :
    prefixSum σ.val (normal σ) k = slack I p (pre σ.val k) := by
  rw [normal_sum,slack,(greedy_best hm σ.val k hk).eq]

lemma greedy_le (hm : matroid I) (σ : Admissible I p r) (τ : Order n) (k : ℕ) :
    prefixSum τ (normal σ) k ≤ slack I p (pre τ k) := by
  rw [normal_sum,slack]
  refine sub_le_sub ?_ le_rfl
  exact_mod_cast rk_ge (inter_subset_right (s₁:=chosen I σ.val) (s₂:=pre τ k))
    (hm.2.1 _ _ inter_subset_left (chosen_base hm σ.val).1)

lemma normal_flat (hm : matroid I) (σ : Admissible I p r) :
    Flat I p r (normal σ) := by
  intro k hk
  rw [←σ.property k hk]
  change prefixSum σ.val (normal σ) k = 0
  have h := mem_filter.mp hk
  rw [greedy_eq hm _ _ (Nat.le_of_lt_succ (mem_range.mp h.1)),σ.property k hk,h.2]

def body (τ : Admissible I p r) : Set (Vector I p r) :=
  {x | ∀ υ : Admissible I p r, eval τ (normal υ) x ≤ 1}

def cell (σ τ : Admissible I p r) : Set (Vector I p r) :=
  {x | x ∈ body τ ∧ ∀ j, 0 ≤ (transform σ τ).mulVec x j}

def cost (σ : Admissible I p r) (x : Vector I p r) :=
  ∑ j : Axis I p r, slack I p (pre σ.val j.val) * x j

lemma polar_support (hm : matroid I) (σ υ : Admissible I p r)
    (x : Vector I p r) (hx : ∀ i, 0 ≤ x i) :
    eval σ (normal υ) x ≤ cost σ x := by
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (greedy_le hm υ σ.val j.val) (hx j))

lemma attain (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r) (x : Vector I p r) :
    eval σ (normal σ) x = cost σ x := by
  apply sum_congr rfl
  intro j _
  rw [col,greedy_eq hm _ _ (bounds hm hp j).2.le]

lemma covariant (hm : matroid I) (hp : Promised I p)
    (σ τ υ : Admissible I p r) (x : Vector I p r) :
    eval σ (normal υ) ((transform σ τ).mulVec x) = eval τ (normal υ) x := by
  rw [coordinates hm hp,←flat_eval (normal_flat hm υ),evaluate]

lemma membership (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (x : Vector I p r) :
    x ∈ cell σ τ ↔
      (∀ j, 0 ≤ (transform σ τ).mulVec x j) ∧ cost σ ((transform σ τ).mulVec x) ≤ 1 := by
  constructor
  · rintro ⟨hb,hx⟩
    refine ⟨hx,?_⟩
    rw [←attain hm hp,covariant hm hp]
    exact hb σ
  · rintro ⟨hx,h⟩
    refine ⟨fun υ => ?_,hx⟩
    rw [←covariant hm hp σ]
    exact (polar_support hm σ υ _ hx).trans h

end Polar
end
end BasisSampling.Program

-- CellImage
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def simplex (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Set (Vector I p r) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

lemma slack_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) (j : Axis I p r) : 0 < slack I p (pre σ.val j.val) :=
  BitsDraw.scaled_pos hm hp hr σ j.val j.property

lemma to_cone (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (z : Vector I p r) :
    (transform σ τ).mulVec ((cellMap σ τ).mulVec z) = (Matrix.diagonal (length σ)).mulVec z := by
  rw [cellMap,Matrix.mulVec_mulVec,←Matrix.mul_assoc,inverse hm hp,Matrix.one_mul]

lemma in_cell (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) {z : Vector I p r} (hz : z ∈ simplex I p r) :
    (cellMap σ τ).mulVec z ∈ cell σ τ := by
  rw [membership hm hp,to_cone hm hp]
  constructor
  · intro j
    rw [Matrix.mulVec_diagonal,length]
    exact mul_nonneg (inv_nonneg.mpr (slack_pos hm hp hr σ j).le) (hz.1 j)
  · refine le_trans (le_of_eq ?_) hz.2
    unfold cost
    apply sum_congr rfl
    intro j _
    rw [Matrix.mulVec_diagonal,length,mul_inv_cancel_left₀ (slack_pos hm hp hr σ j).ne']

theorem cell_image (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) :
    cell σ τ = (cellMap σ τ).mulVec '' simplex I p r := by
  ext x
  constructor
  · intro hx
    rw [membership hm hp] at hx
    let u := (transform σ τ).mulVec x
    let z : Vector I p r := fun j => slack I p (pre σ.val j.val)*u j
    have hz : z ∈ simplex I p r :=
      ⟨fun j => mul_nonneg (slack_pos hm hp hr σ j).le (hx.1 j),hx.2⟩
    have he : (Matrix.diagonal (length σ)).mulVec z = u := by
      funext j
      rw [Matrix.mulVec_diagonal,length]
      exact inv_mul_cancel_left₀ (slack_pos hm hp hr σ j).ne' _
    refine ⟨z,hz,?_⟩
    rw [cellMap,←Matrix.mulVec_mulVec,he]
    unfold u
    rw [Matrix.mulVec_mulVec,inverse hm hp,Matrix.one_mulVec]
  · rintro ⟨z,hz,rfl⟩
    exact in_cell hm hp hr σ τ hz

end Polar
end
end BasisSampling.Program

-- CellCover
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def objective (y : Score n) (σ : Admissible I p r) :=
  ∑ j ∈ free I p r, prefixSum σ.val y j

lemma prefix_next (σ : Order n) (y : Score n) (k : ℕ) (hk : k<n) :
    prefixSum σ y (k+1) = prefixSum σ y k + pos σ y k := by
  have h := increment σ y ⟨k,hk⟩
  rw [pos,dif_pos hk]
  exact (sub_eq_iff_eq_add'.mp h)

lemma sort_gap (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (y : Score n) (hmax : ∀ τ : Admissible I p r, objective y τ ≤ objective y σ) (j : Axis I p r) :
    0 ≤ gaps σ y j := by
  obtain ⟨hpos,hlt⟩ := bounds hm hp j
  let k := j.val-1
  have hk : k+1 = j.val := by unfold k; omega
  have hk' : k<n := by omega
  let i := σ.val.symm ⟨k,hk'⟩
  have hi : (σ.val i).val = k := by simp [i]
  have hstep : (σ.val i).val+1 < n := by omega
  let u := move i σ.val
  have he (t : ℕ) (ht : t ≠ j.val) : pre σ.val t = pre u t :=
    same_pre i σ.val hstep t (by omega)
  have hc : compatible I p r u := by
    intro t ht
    have hu : t ≠ j.val := fun e => (mem_sdiff.mp j.property).2 (e ▸ ht)
    exact (he t hu).symm.trans (σ.property t ht)
  let τ : Admissible I p r := ⟨u,hc⟩
  have hs : prefixSum u y j.val ≤ prefixSum σ.val y j.val := by
    have ha := hmax τ
    unfold objective at ha
    rw [←add_sum_erase _ _ j.property,←add_sum_erase _ (prefixSum σ.val y) j.property] at ha
    have hrest : ∑ l ∈ (free I p r).erase j.val, prefixSum τ.val y l =
        ∑ l ∈ (free I p r).erase j.val, prefixSum σ.val y l := by
      apply sum_congr rfl
      intro l hl
      rw [prefixSum,prefixSum,he l (mem_erase.mp hl).1]
    rw [hrest] at ha
    exact le_of_add_le_add_right ha
  have hswap : pos u y k = pos σ.val y j.val := by
    rw [pos,pos,dif_pos hk',dif_pos hlt]
    congr 1
    apply u.injective
    rw [Equiv.apply_symm_apply]
    have hr : finRotate n (σ.val i) = (⟨j.val,hlt⟩ : Fin n) := by
      apply Fin.ext
      rw [rot_val,Nat.mod_eq_of_lt hstep,hi,hk]
    change _ = Equiv.swap (σ.val i) (finRotate n (σ.val i))
      (σ.val (σ.val.symm ⟨j.val,hlt⟩))
    rw [hr,Equiv.apply_symm_apply σ.val ⟨j.val,hlt⟩,Equiv.swap_apply_right]
    exact Fin.ext hi.symm
  have same : prefixSum σ.val y k = prefixSum u y k := by
    rw [prefixSum,prefixSum,he k (by omega)]
  rw [←hk,prefix_next _ _ _ hk',prefix_next _ _ _ hk',hswap,same] at hs
  exact sub_nonneg.mpr (le_of_add_le_add_left hs)

theorem sort_exists (hm : matroid I) (hp : Promised I p) (r : Order n) (y : Score n) :
    ∃ σ : Admissible I p r, ∀ j, 0 ≤ gaps σ y j := by
  have h : (univ : Finset (Admissible I p r)).Nonempty :=
    ⟨BitsDraw.ref I p r,mem_univ _⟩
  obtain ⟨σ,_,hσ⟩ := univ.exists_max_image (objective y) h
  exact ⟨σ,sort_gap hm hp σ y (fun τ => hσ τ (mem_univ τ))⟩

theorem cover (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r) :
    body τ = ⋃ σ : Admissible I p r, cell σ τ := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨σ,hσ⟩ := sort_exists hm hp r (score τ x)
    refine ⟨σ,hx,?_⟩
    rw [coordinates hm hp]
    exact hσ
  · rintro ⟨σ,hσ⟩
    exact hσ.1

end Polar
end
end BasisSampling.Program

-- CellTies
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma between_free (σ υ : Admissible I p r) {i j : Fin n} (h : υ.val j < υ.val i)
    {k : ℕ} (a : (σ.val i).val < k) (b : k ≤ (σ.val j).val) : k ∈ free I p r := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (by have := (σ.val j).isLt; omega),?_⟩
  intro hk
  have hi := (Pieces.side υ hk i).mpr ((Pieces.side σ hk i).mp a)
  have hj := (Pieces.side σ hk j).mpr ((Pieces.side υ hk j).mp
    (lt_trans (Fin.lt_def.mp h) hi))
  exact hj.not_ge b

lemma sorted_le (σ : Admissible I p r) (y : Score n) (h : ∀ j, 0 ≤ gaps σ y j)
    {a b : ℕ} (hab : a ≤ b) (hf : ∀ k, a < k → k ≤ b → k ∈ free I p r) :
    pos σ.val y b ≤ pos σ.val y a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine le_trans ?_ (ih (fun k hk hk' => hf k hk (by omega)))
    exact sub_nonneg.mp (h ⟨b+1,hf (b+1) (by omega) le_rfl⟩)

lemma sorted_lt (σ : Admissible I p r) (y : Score n) (h : ∀ j, 0 < gaps σ y j)
    {a b : ℕ} (hab : a < b) (hf : ∀ k, a < k → k ≤ b → k ∈ free I p r) :
    pos σ.val y b < pos σ.val y a := by
  have hl : pos σ.val y b < pos σ.val y (b-1) := sub_pos.mp (h ⟨b,hf b hab le_rfl⟩)
  exact lt_of_lt_of_le hl (sorted_le σ y (fun j => (h j).le) (by omega)
    (fun k hk hk' => hf k hk (by omega)))

@[simp] lemma at_pos (σ : Order n) (y : Score n) (i : Fin n) :
    pos σ y (σ i).val = y i := by
  simp [pos]

theorem sort_unique (σ υ : Admissible I p r) (y : Score n)
    (hσ : ∀ j, 0 < gaps σ y j) (hυ : ∀ j, 0 ≤ gaps υ y j) : σ = υ := by
  have h (i j : Fin n) (hij : σ.val i < σ.val j) : υ.val i < υ.val j := by
    rcases lt_trichotomy (υ.val i) (υ.val j) with hh|hh|hh
    · exact hh
    · exact False.elim (hij.ne (congrArg σ.val (υ.val.injective hh)))
    · have h₁ := sorted_lt σ y hσ (Fin.lt_def.mp hij)
        (fun _ a b => between_free σ υ hh a b)
      have h₂ := sorted_le υ y hυ (Fin.lt_def.mp hh).le
        (fun _ a b => between_free υ σ hij a b)
      rw [at_pos,at_pos] at h₁ h₂
      exact False.elim (h₁.not_ge h₂)
  have hm : StrictMono (fun i => υ.val (σ.val.symm i)) := by
    intro i j hij
    apply h
    simpa
  apply Subtype.ext
  ext i
  have he := congrFun hm.eq_id (σ.val i)
  simpa using congrArg Fin.val he.symm

end Polar
end
end BasisSampling.Program

-- CellNull
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory

lemma tie_null (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (j : Axis I p r) :
    volume {x : Vector I p r | (transform σ τ).mulVec x j = 0} = 0 := by
  let f : Vector I p r →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (Matrix.toLin' (transform σ τ))
  change volume (LinearMap.ker f : Set (Vector I p r)) = 0
  apply Measure.addHaar_submodule
  intro he
  let x : Vector I p r := (transform τ σ).mulVec (fun _ => 1)
  have hz : x ∈ LinearMap.ker f := he.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ _))
  change (transform σ τ).mulVec x j = 0 at hz
  unfold x at hz
  rw [Matrix.mulVec_mulVec,inverse hm hp,Matrix.one_mulVec] at hz
  exact one_ne_zero hz

theorem overlap_null (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r)
    {σ υ : Admissible I p r} (hne : σ ≠ υ) :
    AEDisjoint volume (cell σ τ) (cell υ τ) := by
  apply measure_mono_null _ (measure_iUnion_null (tie_null hm hp σ τ))
  rintro x ⟨hx,hy⟩
  apply Set.mem_iUnion.mpr
  by_contra ht
  apply hne
  apply sort_unique σ υ (score τ x)
  · rw [←coordinates hm hp]
    exact fun j => lt_of_le_of_ne (hx.2 j) fun h => ht ⟨j,h.symm⟩
  · rw [←coordinates hm hp]
    exact hy.2

lemma image_volume (M : Matrix (Axis I p r) (Axis I p r) ℝ) (s : Set (Vector I p r)) :
    volume (M.mulVec '' s) = ENNReal.ofReal |M.det| * volume s := by
  rw [←LinearMap.det_toLin']
  exact Measure.addHaar_image_linearMap volume (Matrix.toLin' M) s

end Polar
end
end BasisSampling.Program

-- CellVolume
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory

lemma compact_simplex (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    IsCompact (simplex I p r) := by
  apply (isCompact_Icc (a := (0 : Vector I p r)) (b := 1)).of_isClosed_subset
  · rw [simplex,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))).inter
      (isClosed_le (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  · intro x hx
    refine ⟨hx.1,fun j => le_trans ?_ hx.2⟩
    exact single_le_sum (f:=x) (fun i _ => hx.1 i) (mem_univ j)

lemma positive_simplex (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    0 < volume.real (simplex I p r) := by
  let S : Set (Vector I p r) := {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1}
  have ho : IsOpen S := by
    unfold S
    rw [Set.ofPred_and,Set.ofPred_forall]
    exact (isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))).inter
      (isOpen_lt (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  have hn : S.Nonempty := by
    let d := Fintype.card (Axis I p r)
    refine ⟨fun _ => 1/((d:ℝ)+1),fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hu : S ⊆ simplex I p r := fun _ h => ⟨fun j => (h.1 j).le,h.2.le⟩
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono hu)))
    (compact_simplex I p r).measure_ne_top

lemma compact_cell (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) : IsCompact (cell σ τ) := by
  rw [cell_image hm hp hr]
  exact (compact_simplex I p r).image (Matrix.toLin' (cellMap σ τ)).continuous_of_finiteDimensional

lemma compact_body (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) : IsCompact (body τ) := by
  rw [cover hm hp]
  exact isCompact_iUnion (fun σ => compact_cell hm hp hr σ τ)

theorem volume_cell (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) :
    volume.real (cell σ τ) = weight I p r σ.val * volume.real (simplex I p r) := by
  rw [measureReal_def,cell_image hm hp hr,image_volume,jacobian hm hp hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (weight_pos hm hp hr σ.property).le]
  rfl

end Polar
end
end BasisSampling.Program

-- VolumeLaw
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory

def region (τ : Admissible I p r) (S : Finset (Admissible I p r)) :=
  ⋃ σ ∈ S, cell σ τ

theorem volume_region (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (S : Finset (Admissible I p r)) :
    volume.real (region τ S) = (∑ σ ∈ S, weight I p r σ.val) * volume.real (simplex I p r) := by
  let f (σ : Admissible I p r) := cell σ τ
  have hd : (S : Set _).Pairwise (Function.onFun (AEDisjoint volume) f) :=
    fun _ _ _ _ h => overlap_null hm hp τ h
  unfold region
  rw [measureReal_biUnion_finset₀ hd
    (fun σ _ => (compact_cell hm hp hr σ τ).measurableSet.nullMeasurableSet)
    (fun σ _ => (compact_cell hm hp hr σ τ).measure_ne_top),sum_mul]
  exact sum_congr rfl fun σ _ => volume_cell hm hp hr σ τ

lemma sum_compatible (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    (∑ σ : Admissible I p r, weight I p r σ.val) = ∑ σ, weight I p r σ := by
  let S := univ.filter (compatible I p r)
  have he : ∀ σ, σ ∈ S ↔ compatible I p r σ := by simp [S]
  rw [←sum_subtype S he (weight I p r)]
  apply sum_subset (subset_univ _)
  intro σ _ h
  exact if_neg (mt (he σ).mpr h)

theorem volume_body (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) :
    volume.real (body τ) = (∑ σ, weight I p r σ) * volume.real (simplex I p r) := by
  have he : body τ = region τ univ := by rw [cover hm hp]; simp [region]
  rw [he,volume_region hm hp hr,sum_compatible]

theorem positive_body (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) : 0 < volume.real (body τ) := by
  rw [volume_body hm hp hr]
  exact mul_pos (partition_pos hm hp hr) (positive_simplex I p r)

theorem uniform_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (S : Finset (Admissible I p r)) :
    volume.real (region τ S) / volume.real (body τ) = ∑ σ ∈ S, stationary I p r σ := by
  rw [volume_region hm hp hr,volume_body hm hp hr,
    mul_div_mul_right _ _ (positive_simplex I p r).ne']
  unfold stationary orderLaw
  rw [sum_div]

end Polar
end
end BasisSampling.Program

-- Rays
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

abbrev Square (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Matrix (Axis I p r) (Axis I p r) ℝ
abbrev Choice (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Axis I p r → Admissible I p r × Axis I p r

def frame (τ : Admissible I p r) (c : Choice I p r) : Square I p r :=
  Matrix.of (fun i j => cellMap (c j).1 τ i (c j).2)

def rounded (τ : Admissible I p r) (V : Square I p r) :=
  V.mulVec ⁻¹' body τ

lemma mix_linear (V : Square I p r) (f : Vector I p r →ₗ[ℝ] ℝ) (x : Vector I p r) :
    f (V.mulVec x) = ∑ j, f (V.col j) * x j := by
  have he : V.mulVec x = ∑ j, x j • V.col j := by
    funext i
    rw [Finset.sum_apply]
    simp [Matrix.mulVec,dotProduct,Matrix.col,mul_comm]
  rw [he,map_sum]
  simp [mul_comm]

lemma mix_upper (V : Square I p r) (f : Vector I p r →ₗ[ℝ] ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ j, f (V.col j) ≤ b)
    {x : Vector I p r} (hx : x ∈ simplex I p r) : f (V.mulVec x) ≤ b := by
  rw [mix_linear]
  calc
    _ ≤ ∑ j, b*x j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hf j) (hx.1 j)
    _ = b * ∑ j, x j := (mul_sum _ _ _).symm
    _ ≤ b := mul_le_of_le_one_right hb hx.2

def support (τ υ : Admissible I p r) : Vector I p r →ₗ[ℝ] ℝ where
  toFun := eval τ (normal υ)
  map_add' x y := by simp [eval,mul_add,sum_add_distrib]
  map_smul' c x := by simp [eval,mul_sum, mul_left_comm]

lemma vertex_mem (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (j : Axis I p r) :
    (cellMap σ τ).col j ∈ body τ := by
  rw [←Matrix.mulVec_single_one]
  apply (in_cell hm hp hr σ τ ?_).1
  constructor
  · intro i
    simp [Pi.single_apply]
    split <;> norm_num
  · simp [Pi.single_apply]

theorem inner (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) :
    simplex I p r ⊆ rounded τ (frame τ c) := by
  intro x hx υ
  apply mix_upper (frame τ c) (support τ υ) zero_le_one _ hx
  intro j
  exact vertex_mem hm hp hr (c j).1 τ (c j).2 υ

theorem convex_body (τ : Admissible I p r) : Convex ℝ (body τ) := by
  intro x hx y hy a b ha hb he υ
  change support τ υ (a • x + b • y) ≤ 1
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h₁ : support τ υ x ≤ 1 := hx υ
  have h₂ : support τ υ y ≤ 1 := hy υ
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]

theorem convex_rounded (τ : Admissible I p r) (V : Square I p r) :
    Convex ℝ (rounded τ V) :=
  (convex_body τ).linear_preimage (Matrix.toLin' V)

end Polar
end
end BasisSampling.Program

-- FrameTest
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def Stable (τ : Admissible I p r) (V : Square I p r) :=
  ∀ (i : Axis I p r) (σ : Admissible I p r) (j : Axis I p r),
    |(V.updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |V.det|

lemma replacement (τ : Admissible I p r) (c : Choice I p r)
    (i : Axis I p r) (σ : Admissible I p r) (j : Axis I p r) :
    frame τ (Function.update c i (σ,j)) = (frame τ c).updateCol i ((cellMap σ τ).col j) := by
  ext a b
  rw [Matrix.updateCol_apply]
  by_cases h : b = i
  · subst b
    simp [frame,Matrix.col]
  · simp [frame,h]

def cofactor (V : Square I p r) (i : Axis I p r) : Vector I p r →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp V.cramer

lemma cofactor_value (V : Square I p r) (i : Axis I p r) (x : Vector I p r) :
    cofactor V i x = (V.updateCol i x).det := Matrix.cramer_apply V x i

lemma cofactor_domain (V : Square I p r) (i : Axis I p r) (x : Vector I p r) :
    cofactor V i (V.mulVec x) = V.det * x i := by
  change V.cramer (V.mulVec x) i = _
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem outer (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) {V : Square I p r} (hn : V.det ≠ 0) (hs : Stable τ V)
    {x : Vector I p r} (hx : x ∈ rounded τ V) (i : Axis I p r) : |x i| ≤ 2 := by
  have hy : V.mulVec x ∈ body τ := hx
  rw [cover hm hp,Set.mem_iUnion] at hy
  obtain ⟨σ,hσ⟩ := hy
  rw [cell_image hm hp hr] at hσ
  obtain ⟨z,hz,he⟩ := hσ
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
  rw [mul_comm,←abs_mul,←cofactor_domain,←he]
  have hu (j : Axis I p r) :
      |cofactor V i ((cellMap σ τ).col j)| ≤ 2 * |V.det| := by
    rw [cofactor_value]
    exact hs i σ j
  apply abs_le.mpr
  constructor
  · apply neg_le.mpr
    exact mix_upper _ (-(cofactor V i)) (by positivity)
      (fun j => neg_le.mpr (abs_le.mp (hu j)).1) hz
  · exact mix_upper _ _ (by positivity) (fun j => (abs_le.mp (hu j)).2) hz

end Polar
end
end BasisSampling.Program

-- FrameSize
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma axis_size (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Fintype.card (Axis I p r) ≤ N p := by
  change Fintype.card ↥(free I p r) ≤ N p
  rw [Fintype.card_coe]
  exact (free_le I p r).trans (n_le_N p)

lemma transform_bound (hm : matroid I) (hp : Promised I p)
    (σ τ : Admissible I p r) (i j : Axis I p r) : |transform σ τ i j| ≤ 1 := by
  obtain ⟨hl,hu⟩ := bounds hm hp i
  change |prefixSum τ.val (slope σ i) j.val| ≤ 1
  have he (k : ℕ) (h : k<n) : prefixSum τ.val (atom σ.val k) j.val =
      if σ.val.symm ⟨k,h⟩ ∈ pre τ.val j.val then 1 else 0 := by
    simp [prefixSum,atom_eq σ.val k h]
  have h : prefixSum τ.val (slope σ i) j.val =
      prefixSum τ.val (atom σ.val (i.val-1)) j.val -
      prefixSum τ.val (atom σ.val i.val) j.val := by
    simp [prefixSum,slope,sum_sub_distrib]
  rw [h,he _ (by omega),he _ hu]
  split_ifs <;> norm_num

lemma column_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (i j : Axis I p r) : |cellMap σ τ i j| ≤ 2 ^ N p := by
  rw [cellMap,Matrix.mul_diagonal,abs_mul,length,abs_of_pos (inv_pos.mpr (slack_pos hm hp hr σ j))]
  refine (mul_le_of_le_one_left (inv_nonneg.mpr (slack_pos hm hp hr σ j).le)
    (transform_bound hm hp τ σ i j)).trans ((inverse_le (slack_pos hm hp hr σ j)).trans ?_)
  have h : denom p ≤ 2^N p := (denom_le p).trans
    (Nat.pow_le_pow_right (by decide) (by unfold N; omega))
  exact_mod_cast h

lemma frame_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) :
    |(frame τ c).det| ≤ 2 ^ (2 * N p ^ 2) := by
  let d := Fintype.card (Axis I p r)
  have hd : d ≤ N p := axis_size _ _ _
  have hb : (d:ℝ) ≤ 2 ^ N p := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self (n:=N p)).le
  have hf : (Nat.factorial d:ℝ) ≤ 2 ^ (N p ^ 2) := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hb d).trans (pow_bound hd))
    exact_mod_cast Nat.factorial_le_pow d
  have h := Matrix.det_le (A:=frame τ c) (abv:=AbsoluteValue.abs) (x:=(2:ℝ) ^ N p)
    (fun i j => column_bound hm hp hr (c j).1 τ i (c j).2)
  rw [nsmul_eq_mul] at h
  refine h.trans ?_
  rw [two_mul,pow_add]
  exact mul_le_mul hf (pow_bound hd) (by positivity) (by positivity)

def initial (τ : Admissible I p r) : Choice I p r := fun j => (τ,j)

lemma seed_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) : 1 ≤ |(frame τ (initial τ)).det| * 2^(N p ^ 2) := by
  change 1 ≤ |(cellMap τ τ).det| * 2 ^ (N p ^ 2)
  rw [jacobian hm hp hr]
  exact weight_lower hm hp hr τ.property

end Polar
end
end BasisSampling.Program

-- Rounding
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def Improves (τ : Admissible I p r) (c d : Choice I p r) :=
  (∃ i v, d = Function.update c i v) ∧
  2 * |(frame τ c).det| < |(frame τ d).det|

lemma improvement (τ : Admissible I p r) {c : Choice I p r}
    (h : ¬Stable τ (frame τ c)) : ∃ d, Improves τ c d := by
  unfold Stable at h
  push Not at h
  obtain ⟨i,σ,j,hj⟩ := h
  refine ⟨Function.update c i (σ,j),⟨i,(σ,j),rfl⟩,?_⟩
  rw [replacement]
  exact hj

inductive Updates (τ : Admissible I p r) : ℕ → Choice I p r → Prop where
  | start : Updates τ 0 (initial τ)
  | next {k c d} : Updates τ k c → Improves τ c d → Updates τ (k+1) d

lemma growth (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {τ : Admissible I p r} {k : ℕ} {c : Choice I p r} (h : Updates τ k c) :
    (2:ℝ)^k ≤ |(frame τ c).det| * 2^(N p ^ 2) := by
  induction h with
  | start => simpa using seed_bound hm hp hr τ
  | @next k c d _ hd ih =>
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hd.2.le (by positivity)

theorem pivot_count (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {τ : Admissible I p r} {k : ℕ} {c : Choice I p r} (h : Updates τ k c) :
    k ≤ 3 * N p ^ 2 ∧ (frame τ c).det ≠ 0 := by
  have hg := growth hm hp hr h
  constructor
  · have hb := hg.trans (mul_le_mul_of_nonneg_right (frame_bound hm hp hr τ c) (by positivity))
    rw [←pow_add,show 2*N p^2 + N p^2 = 3*N p^2 by omega] at hb
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hb
  · intro he
    rw [he,abs_zero,zero_mul] at hg
    exact (show 0 < (2:ℝ)^k by positivity).not_ge hg

theorem conditioning (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) :
    ∃ (k : ℕ) (c : Choice I p r), Updates τ k c ∧ k ≤ 3*N p^2 ∧
      (frame τ c).det ≠ 0 ∧ Stable τ (frame τ c) ∧
      simplex I p r ⊆ rounded τ (frame τ c) ∧
      ∀ x ∈ rounded τ (frame τ c), ∀ i, |x i| ≤ 2 := by
  by_contra he
  have many (k : ℕ) : ∃ c, Updates τ k c := by
    induction k with
    | zero => exact ⟨_,.start⟩
    | succ k ih =>
      obtain ⟨c,hc⟩ := ih
      have ⟨hb,hn⟩ := pivot_count hm hp hr hc
      have hs : ¬ Stable τ (frame τ c) := fun h =>
        he ⟨k,c,hc,hb,hn,h,inner hm hp hr τ c,fun _ hx => outer hm hp hr τ hn h hx⟩
      obtain ⟨d,hd⟩ := improvement τ hs
      exact ⟨d,.next hc hd⟩
  obtain ⟨c,hc⟩ := many (3*N p^2+1)
  exact (Nat.not_succ_le_self _) (pivot_count hm hp hr hc).1

end Polar
end
end BasisSampling.Program

-- Submodular
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def Submodular (f : Subsets n → ℝ) :=
  ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

lemma extend (hm : matroid I) {S A : Subsets n} (ha : A ⊆ S) (hi : I A) :
    ∃ B, A ⊆ B ∧ Best I S B := by
  let L := S.powerset.filter (fun B => A ⊆ B ∧ I B)
  have hn : L.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,Subset.rfl,hi⟩⟩
  obtain ⟨B,hB,hmax⟩ := L.exists_max_image Finset.card hn
  obtain ⟨hs,hAB,hI⟩ := mem_filter.mp hB
  refine ⟨B,hAB,best_of_max hm (mem_powerset.mp hs) hI ?_⟩
  intro i hi hin h'
  have h : insert i B ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hs)),hAB.trans (subset_insert i _),h'⟩
  have hh := hmax _ h
  simp [card_insert_of_notMem hin] at hh

theorem rank_submodular (hm : matroid I) (S T : Subsets n) :
    rk I (S ∪ T) + rk I (S ∩ T) ≤ rk I S + rk I T := by
  obtain ⟨A,_,ha⟩ := extend hm (empty_subset (S ∩ T)) hm.1
  obtain ⟨B,hb,hB⟩ := extend hm (ha.1.trans
    (inter_subset_left.trans (subset_union_left (s₂:=T)))) ha.2.1
  have hs : (B ∩ S).card ≤ rk I S := rk_ge inter_subset_right
    (hm.2.1 _ _ inter_subset_left hB.2.1)
  have ht : (B ∩ T).card ≤ rk I T := rk_ge inter_subset_right
    (hm.2.1 _ _ inter_subset_left hB.2.1)
  have hu : B ⊆ (B ∩ S) ∪ (B ∩ T) := by
    intro x hx
    rcases mem_union.mp (hB.1 hx) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have hi : A ⊆ (B ∩ S) ∩ (B ∩ T) := by
    intro x hx
    obtain ⟨hs',ht'⟩ := mem_inter.mp (ha.1 hx)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hb hx,hs'⟩,mem_inter.mpr ⟨hb hx,ht'⟩⟩
  rw [hB.eq,ha.eq]
  exact (Nat.add_le_add (card_le_card hu) (card_le_card hi)).trans
    ((card_union_add_card_inter _ _).le.trans (Nat.add_le_add hs ht))

theorem slack_submodular (hm : matroid I) (p : Fin n → ℚ) :
    Submodular (slack I p) := by
  intro S T
  have h : (rk I (S ∪ T):ℝ) + rk I (S ∩ T) ≤ rk I S + (rk I T:ℝ) := by
    exact_mod_cast rank_submodular hm S T
  unfold slack
  have e : (∑ i ∈ S ∪ T, (p i:ℝ)) + (∑ i ∈ S ∩ T, (p i:ℝ)) =
      (∑ i ∈ S, (p i:ℝ)) + ∑ i ∈ T, (p i:ℝ) := sum_union_inter
  linarith

end Polar
end
end BasisSampling.Program

-- Search
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def mark (S : Subsets n) : Score n := fun i => if i ∈ S then 1 else 0
def ray (τ : Admissible I p r) (S : Subsets n) := gaps τ (mark S)

lemma mark_union (S T : Subsets n) :
    mark (S ∪ T) + mark (S ∩ T) = mark S + mark T := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [mark,hs,ht]

lemma ray_union (τ : Admissible I p r) (S T : Subsets n) :
    ray τ (S ∪ T) + ray τ (S ∩ T) = ray τ S + ray τ T := by
  have he (y z : Score n) : gaps τ (y+z) = gaps τ y + gaps τ z := by
    funext j
    simp only [Pi.add_apply,gaps,diff,pos]
    split_ifs <;> ring
  unfold ray
  rw [←he,mark_union,he]

def testValue (τ : Admissible I p r) (V : Square I p r) (i : Axis I p r)
    (ε : ℝ) (S : Subsets n) : ℝ :=
  2 * |V.det| * slack I p S - ε * cofactor V i (ray τ S)

theorem submodular_test (hm : matroid I) (τ : Admissible I p r) (V : Square I p r)
    (i : Axis I p r) (ε : ℝ) : Submodular (testValue τ V i ε) := by
  intro S T
  have he := congrArg (cofactor V i) (ray_union τ S T)
  rw [map_add,map_add] at he
  have hl := mul_le_mul_of_nonneg_left (slack_submodular hm p S T)
    (show 0 ≤ 2*|V.det| by positivity)
  have he' := congrArg (fun y => ε*y) he
  unfold testValue
  linarith

lemma ray_pre (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (j : Axis I p r) :
    ray τ (pre σ.val j.val) = (transform τ σ).col j := by
  funext i
  rw [ray,←slope_value hm hp]
  change pairing _ _ = prefixSum σ.val (slope τ i) j.val
  simp [pairing,prefixSum,mark,←sum_filter,pre]

lemma ray_cost (hm : matroid I) (σ : Admissible I p r) (S : Subsets n) :
    cost σ (gaps σ (mark S)) ≤ slack I p S := by
  have he : cost σ (gaps σ (mark S)) = pairing (normal σ) (mark S) := by
    rw [flat_eval (normal_flat hm σ) σ]
    unfold cost eval
    refine sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp j.property).1)
    rw [col,greedy_eq hm _ _ hj]
  rw [he]
  have h : pairing (normal σ) (mark S) = ((chosen I σ.val ∩ S).card:ℝ) -
      ∑ i ∈ S, (p i:ℝ) := by
    have h' : pairing (normal σ) (mark S) = ∑ i ∈ S, normal σ i := by
      simp [pairing,mark]
    rw [h']
    unfold normal
    rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [show S.filter (fun i => i ∈ chosen I σ.val) = chosen I σ.val ∩ S by
      ext i; simp [and_comm]]
  rw [h,slack]
  refine sub_le_sub ?_ le_rfl
  exact_mod_cast rk_ge (inter_subset_right (s₁:=chosen I σ.val) (s₂:=S))
    (hm.2.1 _ _ inter_subset_left (chosen_base hm σ.val).1)

end Polar
end
end BasisSampling.Program

-- SearchCorrect
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma weighted_ray (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (S : Subsets n) :
    (cellMap σ τ).mulVec (fun j => slack I p (pre σ.val j.val) * ray σ S j) = ray τ S := by
  rw [cellMap,←Matrix.mulVec_mulVec]
  have he : (Matrix.diagonal (length σ)).mulVec
      (fun j => slack I p (pre σ.val j.val) * ray σ S j) = ray σ S := by
    funext j
    rw [Matrix.mulVec_diagonal,length,inv_mul_cancel_left₀ (slack_pos hm hp hr σ j).ne']
  rw [he,coordinates hm hp,ray,through hm hp]
  rfl

lemma sorted_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (V : Square I p r) (i : Axis I p r)
    (S : Subsets n) (hs : ∀ j, 0 ≤ ray σ S j)
    (hb : ∀ j, |(V.updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |V.det|) :
    |cofactor V i (ray τ S)| ≤ 2 * |V.det| * slack I p S := by
  rw [←weighted_ray hm hp hr σ τ S,mix_linear]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ray_cost hm σ S) (by positivity))
  rw [cost,mul_sum]
  apply sum_le_sum
  intro j _
  have hn := mul_nonneg (slack_pos hm hp hr σ j).le (hs j)
  rw [abs_mul,abs_of_nonneg hn,cofactor_value]
  exact mul_le_mul_of_nonneg_right (hb j) hn

lemma prefix_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (V : Square I p r) (i j : Axis I p r)
    (h : |cofactor V i (ray τ (pre σ.val j.val))| ≤ 2 * |V.det| * slack I p (pre σ.val j.val)) :
    |(V.updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |V.det| := by
  have he : (cellMap σ τ).col j = length σ j • ray τ (pre σ.val j.val) := by
    rw [ray_pre hm hp]
    funext k
    simp [Matrix.col,cellMap,Matrix.mul_diagonal,mul_comm]
  rw [←cofactor_value,he,map_smul,smul_eq_mul,abs_mul,length,
    abs_of_pos (inv_pos.mpr (slack_pos hm hp hr σ j)),inv_mul_le_iff₀ (slack_pos hm hp hr σ j),
    mul_comm (slack I p _)]
  exact h

theorem stable_iff (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (V : Square I p r) :
    Stable τ V ↔ ∀ i S, 0 ≤ testValue τ V i 1 S ∧ 0 ≤ testValue τ V i (-1) S := by
  constructor
  · intro h i S
    obtain ⟨σ,hs⟩ := sort_exists hm hp r (mark S)
    have he := abs_le.mp (sorted_bound hm hp hr σ τ V i S hs (h i σ))
    unfold testValue
    constructor <;> linarith
  · intro h i σ j
    apply prefix_bound hm hp hr
    have he := h i (pre σ.val j.val)
    unfold testValue at he
    apply abs_le.mpr
    constructor <;> linarith

theorem locate_column (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (c : Choice I p r) (i : Axis I p r)
    (S : Subsets n) (hs : ∀ j, 0 ≤ ray σ S j)
    (h : testValue τ (frame τ c) i 1 S < 0 ∨ testValue τ (frame τ c) i (-1) S < 0) :
    ∃ j, Improves τ c (Function.update c i (σ,j)) := by
  by_contra he
  have hn (j : Axis I p r) :
      |((frame τ c).updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |(frame τ c).det| := by
    exact le_of_not_gt fun hh => he ⟨j,⟨i,(σ,j),rfl⟩,by rw [replacement]; exact hh⟩
  have hl := abs_le.mp (sorted_bound hm hp hr σ τ _ i S hs hn)
  unfold testValue at h
  rcases h with h|h <;> linarith

end Polar
end
end BasisSampling.Program

-- TightSets
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def requiresSet (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) : Subsets n :=
  univ.filter (fun j => ∀ S, slack I p S = 0 → i ∈ S → j ∈ S)

lemma req_mem {i j : Fin n} :
    j ∈ requiresSet I p i ↔ ∀ S, slack I p S = 0 → i ∈ S → j ∈ S := by
  simp [requiresSet]

lemma req_self (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :
    i ∈ requiresSet I p i := req_mem.mpr fun _ _ h => h

lemma req_subset {i j : Fin n} (h : j ∈ requiresSet I p i) :
    requiresSet I p j ⊆ requiresSet I p i := by
  intro k hk
  exact req_mem.mpr fun S hz hi => req_mem.mp hk S hz (req_mem.mp h S hz hi)

def forceTest (I : Subsets n → Prop) (p : Fin n → ℚ) (i j : Fin n) (S : Subsets n) :=
  slack I p S + (1 - mark S i) + mark S j

theorem submodular_force (hm : matroid I) (p : Fin n → ℚ) (i j : Fin n) :
    Submodular (forceTest I p i j) := by
  intro S T
  have he (k : Fin n) := congrFun (mark_union S T) k
  simp only [Pi.add_apply] at he
  unfold forceTest
  linarith [slack_submodular hm p S T,he i,he j]

theorem force_oracle (hm : matroid I) (hp : Promised I p) (i j : Fin n) (M : Subsets n)
    (hM : ∀ S, forceTest I p i j M ≤ forceTest I p i j S) :
    j ∈ requiresSet I p i ↔ 0 < forceTest I p i j M := by
  rw [req_mem]
  constructor
  · intro h
    have hu := slack_nonneg hm hp M
    have himp := h M
    by_contra hn
    unfold forceTest mark at hn
    by_cases hi : i ∈ M <;> by_cases hj : j ∈ M <;> simp only [hi,hj,if_true,if_false] at hn <;>
      first | linarith | exact False.elim (hj (himp (by linarith) hi))
  · intro h S hz hi
    by_contra hj
    have hl := h.trans_le (hM S)
    simp [forceTest,mark,hz,hi,hj] at hl

lemma tight_closed (hm : matroid I) (hp : Promised I p) {S T : Subsets n}
    (hs : slack I p S = 0) (ht : slack I p T = 0) :
    slack I p (S ∪ T) = 0 ∧ slack I p (S ∩ T) = 0 := by
  have h := slack_submodular hm p S T
  have ha := slack_nonneg hm hp (S ∪ T)
  have hb := slack_nonneg hm hp (S ∩ T)
  constructor <;> linarith

lemma req_tight (hm : matroid I) (hp : Promised I p) (i : Fin n) :
    slack I p (requiresSet I p i) = 0 := by
  let L := univ.filter (fun S : Subsets n => slack I p S = 0 ∧ i ∈ S)
  have hn : L.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,slack_full hm hp,mem_univ _⟩⟩
  obtain ⟨A,hA,hmin⟩ := L.exists_min_image Finset.card hn
  obtain ⟨_,hz,hi⟩ := mem_filter.mp hA
  have eq : requiresSet I p i = A := by
    ext j
    rw [req_mem]
    refine ⟨fun h => h A hz hi,?_⟩
    intro hj S hs hs'
    have hm' : A ∩ S ∈ L := mem_filter.mpr
      ⟨mem_univ _,(tight_closed hm hp hz hs).2,mem_inter.mpr ⟨hi,hs'⟩⟩
    have he := eq_of_subset_of_card_le inter_subset_left (hmin _ hm')
    exact (mem_inter.mp (he.symm ▸ hj : j ∈ A ∩ S)).2
  rw [eq,hz]

lemma union_req (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    slack I p (S.biUnion (requiresSet I p)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert]
    exact (tight_closed hm hp (req_tight hm hp i) ih).1

theorem tight_iff (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    slack I p S = 0 ↔ ∀ i ∈ S, requiresSet I p i ⊆ S := by
  refine ⟨fun hz i hi _ hj => req_mem.mp hj S hz hi,fun h => ?_⟩
  have he : S.biUnion (requiresSet I p) = S := by
    ext j
    rw [mem_biUnion]
    exact ⟨fun ⟨i,hi,hj⟩ => h i hi hj,fun hj => ⟨j,hj,req_self I p j⟩⟩
  exact he ▸ union_req hm hp S

end Polar
end
end BasisSampling.Program

-- ClassOrder
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def sameSet (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :=
  univ.filter (fun j => requiresSet I p j = requiresSet I p i)

lemma same_nonempty (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :
    (sameSet I p i).Nonempty := ⟨i,by simp [sameSet]⟩

def rep (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) : Fin n :=
  (sameSet I p i).min' (same_nonempty I p i)

def key (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :=
  (requiresSet I p i).card * n + (rep I p i).val

lemma rep_set (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :
    requiresSet I p (rep I p i) = requiresSet I p i :=
  (mem_filter.mp (min'_mem _ (same_nonempty I p i))).2

lemma key_lt {i j : Fin n} (h : (requiresSet I p i).card < (requiresSet I p j).card) :
    key I p i < key I p j := by
  have he := Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr h)
  rw [Nat.succ_mul] at he
  unfold key
  have := (rep I p i).isLt
  omega

lemma eq_key {i j : Fin n} :
    key I p i = key I p j ↔ requiresSet I p i = requiresSet I p j := by
  constructor
  · intro h
    have hc : (requiresSet I p i).card = (requiresSet I p j).card := by
      exact le_antisymm (le_of_not_gt fun hl => (key_lt hl).ne h.symm)
        (le_of_not_gt fun hl => (key_lt hl).ne h)
    have hr : rep I p i = rep I p j := by
      unfold key at h
      rw [hc] at h
      exact Fin.ext (Nat.add_left_cancel h)
    rw [←rep_set I p i,hr,rep_set]
  · intro h
    have he : sameSet I p i = sameSet I p j := by simp [sameSet,h]
    have hr : rep I p i = rep I p j := by
      unfold rep
      congr
    rw [key,key,h,hr]

lemma key_le {i j : Fin n} (h : j ∈ requiresSet I p i) : key I p j ≤ key I p i := by
  rcases (req_subset h).eq_or_ssubset with he|hl
  · exact (eq_key.mpr he).le
  · exact (key_lt (card_lt_card hl)).le

def chainOrder (I : Subsets n → Prop) (p : Fin n → ℚ) : Order n :=
  (Tuple.sort (key I p)).symm

lemma increasing {i j : Fin n} (h : chainOrder I p i ≤ chainOrder I p j) :
    key I p i ≤ key I p j := by
  have h' := Tuple.monotone_sort (key I p) h
  simpa [chainOrder] using h'

theorem separating_prefix (hm : matroid I) (hp : Promised I p) {i j : Fin n}
    (h : key I p j < key I p i) :
    ∃ k ∈ tight I p (chainOrder I p), j ∈ pre (chainOrder I p) k ∧ i ∉ pre (chainOrder I p) k := by
  let L := univ.filter (fun a => key I p j < key I p a)
  let r := chainOrder I p
  have hn : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨b,hb,hb'⟩ := L.exists_min_image (fun a => (r a).val) hn
  have he (a : Fin n) : a ∈ pre r (r b).val ↔ key I p a ≤ key I p j := by
    rw [mem_pre]
    constructor
    · intro ha
      exact le_of_not_gt fun h' => ha.not_ge (hb' a (mem_filter.mpr ⟨mem_univ _,h'⟩))
    · intro ha
      have hh := lt_of_le_of_lt ha (mem_filter.mp hb).2
      exact lt_of_not_ge fun hl => hh.not_ge (increasing (Fin.le_def.mpr hl))
  refine ⟨(r b).val,mem_filter.mpr ⟨mem_range.mpr (by have := (r b).isLt; omega),?_⟩,
    (he j).mpr le_rfl,fun hi => h.not_ge ((he i).mp hi)⟩
  apply (tight_iff hm hp _).mpr
  intro a ha b' hb'
  exact (he b').mpr ((key_le hb').trans ((he a).mp ha))

end Polar
end
end BasisSampling.Program

-- MaximalOrder
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma equal_size (σ τ : Order n) (k : ℕ) :
    (pre σ k).card = (pre τ k).card := by
  refine card_bij (fun i _ => τ.symm (σ i)) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro i _ j _ h
    exact σ.injective (τ.symm.injective h)
  · intro b hb
    exact ⟨σ.symm (τ b),by simpa using hb,by simp⟩

lemma reversed {σ τ : Order n} {k : ℕ} (h : pre σ k ≠ pre τ k) :
    ∃ i j, i ∈ pre σ k ∧ j ∉ pre σ k ∧ i ∉ pre τ k ∧ j ∈ pre τ k := by
  have hn : ¬pre σ k ⊆ pre τ k :=
    fun e => h (eq_of_subset_of_card_le e (equal_size σ τ k).ge)
  have hn' : ¬pre τ k ⊆ pre σ k :=
    fun e => h (eq_of_subset_of_card_le e (equal_size σ τ k).le).symm
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hn'
  exact ⟨i,j,hi,hj',hi',hj⟩

theorem maximal_order (hm : matroid I) (hp : Promised I p) :
    MaxChain I p (chainOrder I p) := by
  intro σ hs k hk
  let r := chainOrder I p
  obtain ⟨hk',hz⟩ := mem_filter.mp hk
  suffices he : pre σ k = pre r k from mem_filter.mpr ⟨hk',he ▸ hz⟩
  by_contra he
  obtain ⟨i,j,hi,hj,hi',hj'⟩ := reversed he
  have hji : key I p j ≤ key I p i := increasing (Fin.le_def.mpr
    ((mem_pre.mp hj').trans_le (le_of_not_gt (mt mem_pre.mpr hi'))).le)
  rcases hji.eq_or_lt with heq|hlt
  · apply hj
    apply (tight_iff hm hp _).mp hz i hi
    rw [←eq_key.mp heq]
    exact req_self I p j
  · obtain ⟨l,hl,hjl,hil⟩ := separating_prefix hm hp hlt
    rw [←hs l hl] at hjl hil
    have h₁ := mem_pre.mp hjl
    have h₂ := le_of_not_gt (mt mem_pre.mpr hil)
    exact hj (mem_pre.mpr ((h₁.trans_le h₂).trans (mem_pre.mp hi)))

end Polar
end
end BasisSampling.Program

-- Slices
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]

abbrev Space (ι : Type) := ι → ℝ
abbrev vol (s : Set (Space ι)) := volume.real s
def lower (A : Set (Space ι)) (i : ι) (t : ℝ) := A ∩ {x | x i ≤ t}
def upper (A : Set (Space ι)) (i : ι) (t : ℝ) := A ∩ {x | t ≤ x i}
variable {A : Set (Space ι)}

omit [Fintype ι] in
lemma lower_compact (ha : IsCompact A) (i : ι) (t : ℝ) : IsCompact (lower A i t) :=
  ha.inter_right (isClosed_le (continuous_apply i) continuous_const)
omit [Fintype ι] in
lemma upper_compact (ha : IsCompact A) (i : ι) (t : ℝ) : IsCompact (upper A i t) :=
  ha.inter_right (isClosed_le continuous_const (continuous_apply i))

lemma plane_null (i : ι) (t : ℝ) : volume {x : Space ι | x i = t} = 0 := by
  rw [←measure_preimage_add_right volume (fun _ => t)]
  have he : (fun x : Space ι => x + (fun _ => t)) ⁻¹' {x | x i = t} =
      (LinearMap.ker (LinearMap.proj i : Space ι →ₗ[ℝ] ℝ) : Set (Space ι)) := by
    ext x
    simp [LinearMap.mem_ker]
  rw [he]
  apply Measure.addHaar_submodule
  intro h
  have hx : (fun _ => (1:ℝ)) ∈ LinearMap.ker (LinearMap.proj i : Space ι →ₗ[ℝ] ℝ) :=
    h.symm ▸ (Submodule.mem_top : _ ∈ (⊤ : Submodule ℝ _))
  exact one_ne_zero (show (1:ℝ) = 0 from hx)

lemma split_volume (ha : IsCompact A) (i : ι) (t : ℝ) :
    vol A = vol (lower A i t) + vol (upper A i t) := by
  have he : lower A i t ∪ upper A i t = A := by
    ext x
    simp only [lower,upper,mem_union,mem_inter_iff,mem_ofPred_eq,←and_or_left,le_total,and_true]
  have hd : AEDisjoint volume (lower A i t) (upper A i t) := by
    apply measure_mono_null _ (plane_null i t)
    exact fun _ h => le_antisymm h.1.2 h.2.2
  rw [←measureReal_union₀ (upper_compact ha i t).measurableSet.nullMeasurableSet hd
    (lower_compact ha i t).measure_ne_top (upper_compact ha i t).measure_ne_top,he]

lemma continuous_slice (ha : IsCompact A) (i : ι) :
    Continuous (fun t => vol (lower A i t)) := by
  let F (t : ℝ) := (lower A i t).indicator (1 : Space ι → ℝ)
  have he (t : ℝ) : vol (lower A i t) = ∫ x, F t x :=
    (integral_indicator_one (lower_compact ha i t).measurableSet).symm
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound:=A.indicator (1 : Space ι → ℝ))
  · exact Eventually.of_forall fun s =>
      (aestronglyMeasurable_const (b:=(1:ℝ))).indicator (lower_compact ha i s).measurableSet
  · apply Eventually.of_forall
    intro s
    apply ae_of_all
    intro x
    by_cases h : x ∈ A <;> simp [F,lower,indicator,h]
    split <;> norm_num
  · exact (integrableOn_const ha.measure_ne_top).integrable_indicator ha.measurableSet
  · have hn : ∀ᵐ x : Space ι ∂volume, x i ≠ t := by
      rw [ae_iff]
      simpa using plane_null i t
    filter_upwards [hn] with x hx
    apply ContinuousAt.congr (f:=fun _ => F t x) continuousAt_const
    rcases hx.lt_or_gt with h|h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [F,lower,indicator,h.le,le_of_lt (show x i < s from hs)]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [F,lower,h.not_ge,(show s < x i from hs).not_ge]

end
end BasisSampling.Geometry

-- BalancedCuts
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]

variable {A B : Set (Space ι)}

lemma nonempty_of_positive (h : 0 < vol A) : A.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
  simp [vol] at h

lemma slice_exists (ha : IsCompact A) (hn : A.Nonempty) (i : ι) {x : ℝ}
    (hx : 0 ≤ x) (hb : x ≤ vol A) : ∃ t, vol (lower A i t) = x := by
  obtain ⟨p,hp,hmin⟩ := ha.exists_isMinOn hn (continuous_apply i).continuousOn
  obtain ⟨q,hq,hmax⟩ := ha.exists_isMaxOn hn (continuous_apply i).continuousOn
  have he : lower A i (p i - 1) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have hu : z i ≤ p i - 1 := hz.2
    exact (hmin hz.1).not_gt (lt_of_le_of_lt hu (sub_lt_self _ one_pos))
  have hf : lower A i (q i) = A := inter_eq_left.mpr fun _ h => hmax h
  have hl : p i - 1 ≤ q i := (sub_le_self _ zero_le_one).trans (hmin hq)
  have hc := intermediate_value_Icc hl (continuous_slice ha i).continuousOn
  have h : x ∈ Icc (vol (lower A i (p i-1))) (vol (lower A i (q i))) := by
    rw [he,hf]
    exact ⟨by simpa [vol] using hx,hb⟩
  obtain ⟨t,_,ht⟩ := hc h
  exact ⟨t,ht⟩

theorem balanced (ha : IsCompact A) (hb : IsCompact B) (hA : 0 < vol A) (hB : 0 < vol B)
    (i : ι) (s : ℝ) :
    ∃ (t z : ℝ), 0 ≤ z ∧ z ≤ 1 ∧
      vol (lower A i s) = z * vol A ∧ vol (lower B i t) = z * vol B ∧
      vol (upper A i s) = (1-z) * vol A ∧ vol (upper B i t) = (1-z) * vol B := by
  let l := vol (lower A i s) / vol A
  have h₀ : 0 ≤ l := div_nonneg measureReal_nonneg hA.le
  have h₁ : l ≤ 1 := (div_le_one hA).mpr
    (measureReal_mono inter_subset_left ha.measure_ne_top)
  obtain ⟨t,ht⟩ := slice_exists hb (nonempty_of_positive hB) i
    (mul_nonneg h₀ hB.le) (mul_le_of_le_one_left hB.le h₁)
  have hl : vol (lower A i s) = l * vol A := (div_mul_cancel₀ _ hA.ne').symm
  exact ⟨t,l,h₀,h₁,hl,ht,by linarith [split_volume ha i s],by linarith [split_volume hb i t]⟩

end
end BasisSampling.Geometry

-- BoxRoom
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def blend (a b : ℝ) (x y : Space ι) : Space ι := fun i => a*x i + b*y i
def spread (A : Set (Space ι)) (δ : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ i, x i - y i ≤ δ

def Room (a b δ : ℝ) (A B C : Set (Space ι)) :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z, dist z (blend a b x y) ≤ δ →
    (∀ i, ∃ u ∈ A, ∃ v ∈ B, blend a b u v i ≤ z i) →
    (∀ i, ∃ u ∈ A, ∃ v ∈ B, z i ≤ blend a b u v i) → z ∈ C

lemma Room.swap (h : Room a b δ A B C) : Room b a δ B A C := by
  have he (x y : Space ι) : blend b a y x = blend a b x y := by
    funext i
    exact add_comm _ _
  intro y hy x hx z hz hl hu
  rw [he] at hz
  apply h x hx y hy z hz
  · intro i
    obtain ⟨v,hv,u,hu,h⟩ := hl i
    rw [he] at h
    exact ⟨u,hu,v,hv,h⟩
  · intro i
    obtain ⟨v,hv,u,hu,h⟩ := hu i
    rw [he] at h
    exact ⟨u,hu,v,hv,h⟩

lemma Room.lower (h : Room a b δ A B C) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) (s t : ℝ) :
    Room a b δ (lower A i s) (lower B i t) (lower C i (a*s+b*t)) := by
  intro x hx y hy z hz hl hu
  constructor
  · apply h x hx.1 y hy.1 z hz
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hl k
      exact ⟨u,hu.1,v,hv.1,he⟩
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hu k
      exact ⟨u,hu.1,v,hv.1,he⟩
  · obtain ⟨u,hu,v,hv,he⟩ := hu i
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
      (mul_le_mul_of_nonneg_left hv.2 hb))

lemma Room.upper (h : Room a b δ A B C) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) (s t : ℝ) :
    Room a b δ (upper A i s) (upper B i t) (upper C i (a*s+b*t)) := by
  intro x hx y hy z hz hl hu
  constructor
  · apply h x hx.1 y hy.1 z hz
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hl k
      exact ⟨u,hu.1,v,hv.1,he⟩
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hu k
      exact ⟨u,hu.1,v,hv.1,he⟩
  · obtain ⟨u,hu,v,hv,he⟩ := hl i
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
      (mul_le_mul_of_nonneg_left hv.2 hb)) he

omit [Fintype ι] in
lemma bounds_box (h : IsCompact A) (hn : A.Nonempty) :
    ∃ l u : Space ι, l ≤ u ∧ A ⊆ Icc l u ∧
      (∀ i, ∃ x ∈ A, x i = l i) ∧ (∀ i, ∃ x ∈ A, x i = u i) := by
  choose L hL hmin using fun i : ι => h.exists_isMinOn hn (continuous_apply i).continuousOn
  choose U hU hmax using fun i : ι => h.exists_isMaxOn hn (continuous_apply i).continuousOn
  exact ⟨fun i => L i i,fun i => U i i,fun i => hmin i (hU i),
    fun _ hx => ⟨fun i => hmin i hx,fun i => hmax i hx⟩,
    fun i => ⟨_,hL i,rfl⟩,fun i => ⟨_,hU i,rfl⟩⟩

end
end BasisSampling.Geometry

-- BoxVolume
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

omit [Fintype ι] in
lemma blend_le (ha : 0 ≤ a) (hb : 0 ≤ b) {l u m v : Space ι} (h : l ≤ u) (k : m ≤ v) :
    blend a b l m ≤ blend a b u v :=
  fun i => add_le_add (mul_le_mul_of_nonneg_left (h i) ha) (mul_le_mul_of_nonneg_left (k i) hb)

lemma box_le (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {l u m v : Space ι} (h : l ≤ u) (k : m ≤ v) :
    vol (Icc l u) ^ a * vol (Icc m v) ^ b ≤ vol (Icc (blend a b l m) (blend a b u v)) := by
  simp only [vol,measureReal_def, Real.volume_Icc_pi_toReal h,Real.volume_Icc_pi_toReal k,
    Real.volume_Icc_pi_toReal (blend_le ha hb h k)]
  rw [←Real.finsetProd_rpow _ _ (fun i _ => sub_nonneg.mpr (h i)),
    ←Real.finsetProd_rpow _ _ (fun i _ => sub_nonneg.mpr (k i)),
    ←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (h i)) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (k i)) _)
  · intro i _
    refine (Real.geom_mean_le_arith_mean2_weighted ha hb
      (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (k i)) he).trans_eq ?_
    unfold blend
    ring

omit [Fintype ι] in
lemma spread_blend (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hs : spread A δ) (ht : spread B δ)
    {x y u v : Space ι} (hx : x ∈ A) (hy : y ∈ B) (hu : u ∈ A) (hv : v ∈ B) (i : ι) :
    blend a b x y i - blend a b u v i ≤ δ := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (hs x hx u hu i) ha)
    (mul_le_mul_of_nonneg_left (ht y hy v hv i) hb)
  rw [←add_mul,he,one_mul] at h
  unfold blend
  linarith

lemma small_room (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hd : 0 ≤ δ)
    (hn : A.Nonempty) (hm : B.Nonempty) (hs : spread A δ) (ht : spread B δ)
    (hr : Room a b δ A B C) {z : Space ι}
    (hl : ∀ i, ∃ u ∈ A, ∃ v ∈ B, blend a b u v i ≤ z i)
    (hu : ∀ i, ∃ u ∈ A, ∃ v ∈ B, z i ≤ blend a b u v i) : z ∈ C := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hm
  refine hr x hx y hy z ?_ hl hu
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hd]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  obtain ⟨p,hp,q,hq,h₁⟩ := hl i
  obtain ⟨u,hU,v,hV,h₂⟩ := hu i
  constructor
  · linarith [spread_blend ha hb he hs ht hx hy hp hq i]
  · linarith [spread_blend ha hb he hs ht hU hV hx hy i]

theorem small_sets (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hd : 0 ≤ δ)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hn : A.Nonempty) (hm : B.Nonempty) (hs : spread A δ) (ht : spread B δ)
    (hr : Room a b δ A B C) : vol A ^ a * vol B ^ b ≤ vol C := by
  obtain ⟨l,u,h,ha',hl,hu⟩ := bounds_box hA hn
  obtain ⟨m,v,k,hb',hm',hv⟩ := bounds_box hB hm
  have h₁ := measureReal_mono (μ:=volume) ha' isCompact_Icc.measure_ne_top
  have h₂ := measureReal_mono (μ:=volume) hb' isCompact_Icc.measure_ne_top
  refine le_trans (mul_le_mul (Real.rpow_le_rpow measureReal_nonneg h₁ ha)
    (Real.rpow_le_rpow measureReal_nonneg h₂ hb) (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_nonneg measureReal_nonneg _)) ((box_le ha hb he h k).trans ?_)
  apply measureReal_mono _ hC.measure_ne_top
  intro z hz
  apply small_room ha hb he hd hn hm hs ht hr
  · intro i
    obtain ⟨x,hx,he₁⟩ := hl i
    obtain ⟨y,hy,he₂⟩ := hm' i
    refine ⟨x,hx,y,hy,?_⟩
    rw [blend,he₁,he₂]
    exact hz.1 i
  · intro i
    obtain ⟨x,hx,he₁⟩ := hu i
    obtain ⟨y,hy,he₂⟩ := hv i
    refine ⟨x,hx,y,hy,?_⟩
    rw [blend,he₁,he₂]
    exact hz.2 i

end
end BasisSampling.Geometry

-- FiniteCuts
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def Separates (D : Finset (ι × ℝ)) (A : Set (Space ι)) (δ : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, (∃ i, δ < x i - y i) → ∃ q ∈ D, y q.1 < q.2 ∧ q.2 < x q.1

variable {D : Finset (ι × ℝ)} {q : ι × ℝ}
omit [Fintype ι] in
lemma Separates.mono (h : Separates D A δ) (hs : B ⊆ A) : Separates D B δ :=
  fun x hx y hy => h x (hs hx) y (hs hy)

omit [Fintype ι] in
lemma done_spread (h : Separates ∅ A δ) : spread A δ := by
  intro x hx y hy i
  exact le_of_not_gt fun h' => by
    obtain ⟨q,hq,_⟩ := h x hx y hy ⟨i,h'⟩
    exact Finset.notMem_empty _ hq

omit [Fintype ι] in
lemma drop_left (h : Separates (insert q D) A δ) : Separates D (lower A q.1 q.2) δ := by
  intro x hx y hy hxy
  obtain ⟨p,hp,h₁,h₂⟩ := h x hx.1 y hy.1 hxy
  have hn : p ≠ q := by
    intro he
    subst p
    exact h₂.not_ge hx.2
  exact ⟨p,(Finset.mem_insert.mp hp).resolve_left hn,h₁,h₂⟩

omit [Fintype ι] in
lemma drop_right (h : Separates (insert q D) A δ) : Separates D (upper A q.1 q.2) δ := by
  intro x hx y hy hxy
  obtain ⟨p,hp,h₁,h₂⟩ := h x hx.1 y hy.1 hxy
  have hn : p ≠ q := by
    intro he
    subst p
    exact h₁.not_ge hy.2
  exact ⟨p,(Finset.mem_insert.mp hp).resolve_left hn,h₁,h₂⟩

theorem finite_cuts (hA : IsCompact A) (hd : 0 < δ) :
    ∃ D, Separates D A δ := by
  let G := {z : Space ι × Space ι | ∀ i, z.1 i - z.2 i < δ}
  let U := fun p : ι × ℝ => {z : Space ι × Space ι | z.2 p.1 < p.2 ∧ p.2 < z.1 p.1}
  have hg : IsOpen G := by
    unfold G
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd))
      continuous_const
  have ho (p : ι × ℝ) : IsOpen (U p) := by
    unfold U
    rw [Set.ofPred_and]
    exact (isOpen_lt ((continuous_apply p.1).comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_apply p.1).comp continuous_fst))
  have hs : (A ×ˢ A) ∩ Gᶜ ⊆ ⋃ p, U p := by
    intro z hz
    have hn : ¬∀ i, z.1 i - z.2 i < δ := hz.2
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨t,ht,ht'⟩ := exists_between (sub_pos.mp (lt_of_lt_of_le hd hi))
    exact mem_iUnion.mpr ⟨(i,t),ht,ht'⟩
  obtain ⟨D,hD⟩ := ((hA.prod hA).inter_right hg.isClosed_compl).elim_finite_subcover U ho hs
  refine ⟨D,?_⟩
  rintro x hx y hy ⟨i,hi⟩
  have h : (x,y) ∈ (A ×ˢ A) ∩ Gᶜ := ⟨⟨hx,hy⟩,fun e => hi.not_ge (e i).le⟩
  obtain ⟨q,hq,hxy⟩ := mem_iUnion₂.mp (hD h)
  exact ⟨q,hq,hxy⟩

end
end BasisSampling.Geometry

-- BoxAssembly
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

lemma scale_volume (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (t*u)^a * (t*v)^b = t * (u^a*v^b) := by
  rw [Real.mul_rpow ht hu,Real.mul_rpow ht hv,mul_mul_mul_comm,
    ←Real.rpow_add_of_nonneg ht ha hb,he,Real.rpow_one]

lemma combine_volume (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C) (i : ι) (s : ℝ)
    (hl : ∀ t, vol (lower A i s)^a * vol (lower B i t)^b ≤ vol (lower C i (a*s+b*t)))
    (hu : ∀ t, vol (upper A i s)^a * vol (upper B i t)^b ≤ vol (upper C i (a*s+b*t))) :
    vol A ^ a * vol B ^ b ≤ vol C := by
  rcases (measureReal_nonneg (μ:=volume) (s:=A)).eq_or_lt with hz|hn
  · rw [vol,←hz,Real.zero_rpow ha.ne',zero_mul]
    exact measureReal_nonneg
  rcases (measureReal_nonneg (μ:=volume) (s:=B)).eq_or_lt with hz|hm
  · change vol A ^ a * volume.real B ^ b ≤ vol C
    rw [←hz,Real.zero_rpow hb.ne',mul_zero]
    exact measureReal_nonneg
  obtain ⟨t,z,hz,hz',h₁,h₂,h₃,h₄⟩ := balanced hA hB hn hm i s
  have H := add_le_add (hl t) (hu t)
  rw [h₁,h₂,h₃,h₄,scale_volume ha.le hb.le he hz hn.le hm.le,
    scale_volume ha.le hb.le he (sub_nonneg.mpr hz') hn.le hm.le,
    ←add_mul,add_sub_cancel,one_mul,←split_volume hC] at H
  exact H

theorem first_small (ha : 0 < a) (hb : 0 < b) (he : a+b=1) (hd : 0 ≤ δ)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hs : spread A δ) {E : Finset (ι × ℝ)} (ht : Separates E B δ)
    (hr : Room a b δ A B C) : vol A ^ a * vol B ^ b ≤ vol C := by
  induction E using Finset.induction_on generalizing A B C with
  | empty =>
    rcases A.eq_empty_or_nonempty with h|hn
    · simp [h,vol,Real.zero_rpow ha.ne',measureReal_nonneg]
    rcases B.eq_empty_or_nonempty with h|hm
    · simp [h,vol,Real.zero_rpow hb.ne',measureReal_nonneg]
    exact small_sets ha.le hb.le he hd hA hB hC hn hm hs (done_spread ht) hr
  | @insert q E _ ih =>
    rw [mul_comm]
    apply combine_volume hb ha (by rw [add_comm,he]) hB hA hC q.1 q.2
    · intro t
      rw [mul_comm]
      exact ih (lower_compact hA _ _) (lower_compact hB _ _) (lower_compact hC _ _)
        (fun _ hx _ hy => hs _ hx.1 _ hy.1) (drop_left ht)
        (hr.swap.lower hb.le ha.le q.1 q.2 t).swap
    · intro t
      rw [mul_comm]
      exact ih (upper_compact hA _ _) (upper_compact hB _ _) (upper_compact hC _ _)
        (fun _ hx _ hy => hs _ hx.1 _ hy.1) (drop_right ht)
        (hr.swap.upper hb.le ha.le q.1 q.2 t).swap

theorem by_cuts (ha : 0 < a) (hb : 0 < b) (he : a+b=1) (hd : 0 ≤ δ)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    {D E : Finset (ι × ℝ)} (hs : Separates D A δ) (ht : Separates E B δ)
    (hr : Room a b δ A B C) : vol A ^ a * vol B ^ b ≤ vol C := by
  induction D using Finset.induction_on generalizing A B C with
  | empty => exact first_small ha hb he hd hA hB hC (done_spread hs) ht hr
  | @insert q D _ ih =>
    apply combine_volume ha hb he hA hB hC q.1 q.2
    · intro t
      exact ih (lower_compact hA _ _) (lower_compact hB _ _) (lower_compact hC _ _)
        (drop_left hs) (ht.mono inter_subset_left) (hr.lower ha.le hb.le _ _ t)
    · intro t
      exact ih (upper_compact hA _ _) (upper_compact hB _ _) (upper_compact hC _ _)
        (drop_right hs) (ht.mono inter_subset_left) (hr.upper ha.le hb.le _ _ t)

end
end BasisSampling.Geometry

-- BrunnMinkowski
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

theorem compact_image_bound (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (h : ∀ x ∈ A, ∀ y ∈ B, blend a b x y ∈ C) :
    vol A ^ a * vol B ^ b ≤ vol C := by
  have hn := tendsto_measure_cthickening_of_isClosed (μ:=volume)
    ⟨1,one_pos,(hC.cthickening (r:=1)).measure_ne_top⟩ hC.isClosed
  have hl : Tendsto (fun r => vol (Metric.cthickening r C)) (𝓝[>] 0) (𝓝 (vol C)) :=
    ((ENNReal.tendsto_toReal hC.measure_ne_top).comp hn).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  obtain ⟨D,hD⟩ := finite_cuts hA hd'
  obtain ⟨E,hE⟩ := finite_cuts hB hd'
  apply by_cuts ha hb he hd'.le hA hB hC.cthickening hD hE
  intro x hx y hy z hz _ _
  exact Metric.mem_cthickening_of_dist_le z _ _ _ (h x hx y hy) hz

def combination (a b : ℝ) (A B : Set (Space ι)) :=
  (fun p : Space ι × Space ι => blend a b p.1 p.2) '' (A ×ˢ B)

omit [Fintype ι] in
lemma combination_compact (hA : IsCompact A) (hB : IsCompact B) (a b : ℝ) :
    IsCompact (combination a b A B) := by
  apply (hA.prod hB).image
  exact continuous_pi fun i =>
    (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply i).comp continuous_snd))

theorem brunn_minkowski (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) :
    vol A ^ a * vol B ^ b ≤ vol (combination a b A B) :=
  compact_image_bound ha hb he hA hB (combination_compact hA hB a b)
    fun x hx y hy => ⟨(x,y),⟨hx,hy⟩,rfl⟩

end
end BasisSampling.Geometry

-- Separation
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

lemma geometric_growth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hs : 2*x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    x + b/2*x ≤ x^a * y^b := by
  let z := x^a * y^b
  have hz : 0 ≤ z := mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy.le _)
  have heq : z * (x^b*y^a) = x*y := by
    unfold z
    rw [mul_mul_mul_comm,←Real.rpow_add_of_nonneg hx ha hb,
      ←Real.rpow_add_of_nonneg hy.le hb ha,add_comm b a,he,Real.rpow_one,Real.rpow_one]
  have h : x^b*y^a ≤ (1-b/2)*y := by
    refine (Real.geom_mean_le_arith_mean2_weighted hb ha hx hy.le (by rw [add_comm,he])).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs hb,congrArg (fun t => t*y) he]
  have h' : x ≤ z*(1-b/2) := by
    apply le_of_mul_le_mul_right _ hy
    rw [←heq,mul_assoc z (1-b/2) y]
    exact mul_le_mul_of_nonneg_left h hz
  have hxz : x ≤ z := h'.trans (mul_le_of_le_one_right hz (by linarith))
  change x + b/2*x ≤ z
  nlinarith [mul_le_mul_of_nonneg_left hxz hb]

lemma separate_growth (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∃ i, 4*b < |y i - x i|)
    (h₀ : 0 < b) (h₁ : b < 1) (hm : vol A ≤ vol B) :
    vol A + vol B + b/2*vol A ≤ vol C := by
  have hsep : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := hs x hx x hy
    rw [sub_self,abs_zero] at hi
    linarith
  have bound {D : Set (Space ι)} (hD : IsCompact D) (hsub : D ⊆ C) (hne : Disjoint D B) :
      vol D + vol B ≤ vol C := by
    have hu := measureReal_mono (μ:=volume) (union_subset hsub hb) hC.measure_ne_top
    rwa [measureReal_union hne hB.measurableSet hD.measure_ne_top hB.measure_ne_top] at hu
  have hh : 2*vol A ≤ vol C := by linarith [bound hA ha hsep]
  have hg := geometric_growth measureReal_nonneg hp hh (sub_nonneg.mpr h₁.le)
    h₀.le (sub_add_cancel 1 b)
  have he := brunn_minkowski (sub_pos.mpr h₁) h₀ (sub_add_cancel 1 b) hA hC
  have hin : combination (1-b) b A C ⊆ C := by
    rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact hc (ha hx) hy (sub_nonneg.mpr h₁.le) h₀.le (sub_add_cancel 1 b)
  have hout : Disjoint (combination (1-b) b A C) B := by
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ hz
    obtain ⟨i,hi⟩ := hs x hx _ hz
    dsimp [blend] at hi
    apply hi.not_ge
    have hu := mul_le_mul_of_nonneg_left (hd x (ha hx) y hy i) h₀.le
    have hl := mul_le_mul_of_nonneg_left (hd y hy x (ha hx) i) h₀.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [bound (combination_compact hA hC _ _) hin hout]

theorem separated_sets (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∃ i, 4*b < |y i - x i|)
    (h₀ : 0 < b) (h₁ : b < 1) :
    vol A + vol B + b/2 * min (vol A) (vol B) ≤ vol C := by
  rcases le_total (vol A) (vol B) with he|he
  · rw [min_eq_left he]
    exact separate_growth hA hB hC hp ha hb hc hd hs h₀ h₁ he
  · rw [min_eq_right he,add_comm (vol A)]
    refine separate_growth hB hA hC hp hb ha hc hd ?_ h₀ h₁ he
    intro y hy x hx
    obtain ⟨i,hi⟩ := hs x hx y hy
    exact ⟨i,by rw [abs_sub_comm]; exact hi⟩

end
end BasisSampling.Geometry

-- CubeOverlap
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def cube (c : Space ι) (r : ℝ) (x : Space ι) :=
  Icc (fun i => x i + c i - r) (fun i => x i + c i + r)

def cubeVol (ι : Type) [Fintype ι] (r : ℝ) := (2*r)^Fintype.card ι
variable {r ρ : ℝ} {c x y : Space ι}

omit [Fintype ι] in
lemma cube_compact (c : Space ι) (r : ℝ) (x : Space ι) : IsCompact (cube c r x) :=
  isCompact_Icc

lemma cube_size (c : Space ι) (hr : 0 ≤ r) (x : Space ι) :
    vol (cube c r x) = cubeVol ι r := by
  have he : (fun i => x i + c i - r) ≤ (fun i => x i + c i + r) := by
    intro i
    dsimp
    linarith
  rw [vol,measureReal_def,cube,Real.volume_Icc_pi_toReal he]
  simp [show ∀ z : ℝ, z + r - (z - r) = 2*r from fun _ => by ring,cubeVol]

lemma cube_pos (ι : Type) [Fintype ι] (hr : 0 < r) : 0 < cubeVol ι r := by
  unfold cubeVol
  positivity

lemma reduced_cube (hr : 0 < r) (hs : ρ ≤ 2*r)
    (h : (Fintype.card ι:ℝ) * ρ ≤ r/2) :
    3/4 * cubeVol ι r ≤ cubeVol ι (r-ρ/2) := by
  let d := Fintype.card ι
  have h₀ : -2 ≤ -(ρ/(2*r)) := by
    have := (div_le_one (by positivity : 0 < 2*r)).mpr hs
    linarith
  have h₁ : (d:ℝ) * (ρ/(2*r)) ≤ 1/4 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*r)]
    linarith
  have hl : (3:ℝ)/4 ≤ (1 + -(ρ/(2*r)))^d :=
    le_trans (by linarith) (one_add_mul_le_pow h₀ d)
  have he : 2*(r-ρ/2) = (1 + -(ρ/(2*r)))*(2*r) := by
    have := (show 2*r ≠ 0 by positivity)
    field_simp
    ring
  unfold cubeVol
  rw [he,mul_pow (1 + -(ρ/(2*r))) (2*r)]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem overlap (hr : 0 < r) (hs : ρ ≤ 2*r)
    (h : (Fintype.card ι:ℝ) * ρ ≤ r/2) (c : Space ι) (hp : ∀ i, |y i - x i| ≤ ρ) :
    3/4 * cubeVol ι r ≤ vol (cube c r x ∩ cube c r y) := by
  let m := fun i => (x i + y i)/2
  have hu : cube c (r-ρ/2) m ⊆ cube c r x ∩ cube c r y := by
    intro z hz
    obtain ⟨hl,hh⟩ := hz
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro i <;>
      have hs' := abs_le.mp (hp i) <;> have ha := hl i <;> have hb := hh i <;>
      dsimp [m] at ha hb ⊢ <;> linarith
  refine (reduced_cube hr hs h).trans ?_
  rw [←cube_size c (by linarith : 0 ≤ r-ρ/2) m]
  exact measureReal_mono hu ((cube_compact _ _ _).inter (cube_compact _ _ _)).measure_ne_top

end
end BasisSampling.Geometry

-- Quiet
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {r ρ : ℝ} {c : Space ι} {U V : Set (Space ι)}

def quiet (A V : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  {x ∈ A | vol (cube c r x ∩ V) ≤ cubeVol ι r / 4}

theorem quiet_apart (hU : IsCompact U) (hV : IsCompact V)
    (hr : 0 < r) (hs : ρ ≤ 2*r) (h : (Fintype.card ι:ℝ) * ρ ≤ r/2)
    (hc : ∀ x ∈ A, cube c r x ⊆ U ∪ V) {x y : Space ι}
    (hx : x ∈ quiet A V c r) (hy : y ∈ quiet B U c r) :
    ∃ i, ρ < |y i - x i| := by
  by_contra hn
  push Not at hn
  have he : cube c r x ∩ cube c r y ⊆ (cube c r x ∩ V) ∪ (cube c r y ∩ U) := by
    intro z hz
    rcases hc x hx.1 hz.1 with h|h
    · exact Or.inr ⟨hz.2,h⟩
    · exact Or.inl ⟨hz.1,h⟩
  have hm := (((cube_compact c r x).inter hV).union ((cube_compact c r y).inter hU)).measure_ne_top
    (μ:=volume)
  have hl := (overlap hr hs h c hn).trans ((measureReal_mono he hm).trans (measureReal_union_le _ _))
  change 3/4 * cubeVol ι r ≤ vol (cube c r x ∩ V) + vol (cube c r y ∩ U) at hl
  linarith [hx.2,hy.2,cube_pos ι hr]

theorem closure_apart (h : ∀ x ∈ A, ∀ y ∈ B, ∃ i, ρ < |y i - x i|)
    {t : ℝ} (ht : t < ρ) (x : Space ι) (hx : x ∈ closure A)
    (y : Space ι) (hy : y ∈ closure B) : ∃ i, t < |y i - x i| := by
  let S := {z : Space ι × Space ι | ∃ i, ρ ≤ |z.2 i - z.1 i|}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
      (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).abs
  have hu : A ×ˢ B ⊆ S := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain ⟨i,hi⟩ := h u hu v hv
    exact ⟨i,hi.le⟩
  have hm : (x,y) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := closure_minimal hu hs hm
  exact ⟨i,ht.trans_le hi⟩

theorem quiet_volumes (hU : IsCompact U) (hV : IsCompact V)
    (hr : 0 < r) (hs : ρ ≤ 2*r) (h : (Fintype.card ι:ℝ) * ρ ≤ r/2)
    (hc : ∀ x ∈ A, cube c r x ⊆ U ∪ V)
    (hC : IsCompact C) (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hv : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4)
    (h₀ : 0 < b) (h₁ : b < 1) (ht : 4*b < ρ) :
    let l := vol (closure (quiet A V c r))
    let u := vol (closure (quiet B U c r))
    l + u + b/2 * min l u ≤ vol C := by
  have hx : quiet A V c r ⊆ C := fun _ hz => ha hz.1
  have hy : quiet B U c r ⊆ C := fun _ hz => hb hz.1
  exact separated_sets (hC.closure_of_subset hx) (hC.closure_of_subset hy) hC hp
    (closure_minimal hx hC.isClosed) (closure_minimal hy hC.isClosed) hv hd
    (closure_apart (fun _ hx _ hy => quiet_apart hU hV hr hs h hc hx hy) ht) h₀ h₁

end
end BasisSampling.Geometry

-- Proposal
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

abbrev productVolume (ι : Type) [Fintype ι] : Measure (Space ι × Space ι) :=
  volume.prod volume

def pairs (A B : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  (A ×ˢ B) ∩ {z | z.2 ∈ cube c r z.1}

def transfer (A B : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  (productVolume ι).real (pairs A B c r)

variable {r : ℝ} {c : Space ι}

omit [Fintype ι] in
lemma pairs_compact (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    IsCompact (pairs A B c r) := by
  apply (ha.prod hb).inter_right
  have he : {z : Space ι × Space ι | z.2 ∈ cube c r z.1} =
      {z | ∀ i, z.1 i + c i - r ≤ z.2 i ∧ z.2 i ≤ z.1 i + c i + r} := by
    ext z
    exact (forall_and).symm
  rw [he,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_and]
  have hx : Continuous (fun z : Space ι × Space ι => z.1 i) := by fun_prop
  have hy : Continuous (fun z : Space ι × Space ι => z.2 i) := by fun_prop
  exact (isClosed_le ((hx.add continuous_const).sub continuous_const) hy).inter
    (isClosed_le hy ((hx.add continuous_const).add continuous_const))

omit [Fintype ι] in
lemma flip_cube (x y : Space ι) (c : Space ι) (r : ℝ) :
    y ∈ cube c r x ↔ x ∈ cube (-c) r y := by
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> intro i <;>
    have h := hl i <;> have h' := hu i <;> dsimp at h h' ⊢ <;> linarith

theorem transfer_reverse (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    transfer A B c r = transfer B A (-c) r := by
  have he : pairs A B c r = Prod.swap ⁻¹' pairs B A (-c) r := by
    ext z
    change (z.1 ∈ A ∧ z.2 ∈ B) ∧ z.2 ∈ cube c r z.1 ↔
      (z.2 ∈ B ∧ z.1 ∈ A) ∧ z.1 ∈ cube (-c) r z.2
    rw [flip_cube]
    tauto
  simp only [transfer,measureReal_def,productVolume,he,
    ←Measure.map_apply measurable_swap (pairs_compact hb ha (-c) r).measurableSet,
    Measure.prod_swap]

lemma pair_integral (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    productVolume ι (pairs A B c r) =
      ∫⁻ x, A.indicator (fun x => volume (cube c r x ∩ B)) x := by
  rw [productVolume,Measure.prod_apply (pairs_compact ha hb c r).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [pairs,hx,and_comm]
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' pairs A B c r = ∅ := by
      ext y
      simp [pairs,hx]
    rw [he,measure_empty]

theorem transfer_upper (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (hr : 0 ≤ r) :
    transfer A B c r ≤ vol A * cubeVol ι r := by
  let Q := cube c r (0 : Space ι)
  have he (x : Space ι) : volume (cube c r x) = volume Q := by
    apply (ENNReal.toReal_eq_toReal_iff' (cube_compact _ _ _).measure_ne_top
      (cube_compact _ _ _).measure_ne_top).mp
    exact (cube_size c hr x).trans (cube_size c hr 0).symm
  have hl : productVolume ι (pairs A B c r) ≤ volume Q * volume A := by
    rw [pair_integral ha hb,←setLIntegral_const,←lintegral_indicator ha.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      exact (measure_mono inter_subset_left).trans_eq (he x)
    · simp [hx]
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (cube_compact _ _ _).measure_ne_top
    ha.measure_ne_top) hl
  rw [ENNReal.toReal_mul,mul_comm] at hm
  rw [←cube_size c hr 0]
  exact hm

end
end BasisSampling.Geometry

-- Crossing
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {r : ℝ} {c : Space ι} {U V D : Set (Space ι)}

lemma transfer_lower (hU : IsCompact U) (hV : IsCompact V)
    (hD : MeasurableSet D) (hs : D ⊆ U) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ D, w ≤ vol (cube c r x ∩ V)) :
    w * vol D ≤ transfer U V c r := by
  have he : ENNReal.ofReal w * volume D ≤ productVolume ι (pairs U V c r) := by
    rw [pair_integral hU hV,←setLIntegral_const,←lintegral_indicator hD]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (hs hx)]
      exact (ENNReal.ofReal_le_of_le_toReal (h x hx))
    · rw [indicator_of_notMem hx]
      exact bot_le
  have ht := ENNReal.toReal_mono (pairs_compact hU hV c r).measure_ne_top he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw] at ht
  exact ht

lemma quiet_sub (hA : IsCompact A) (V : Set (Space ι)) (c : Space ι) (r : ℝ) :
    closure (quiet A V c r) ⊆ A :=
  closure_minimal (fun _ hx => hx.1) hA.isClosed

lemma quiet_lower (hA : IsCompact A) (hU : IsCompact U) (hV : IsCompact V)
    (ha : A ⊆ U) (c : Space ι) (hr : 0 < r) :
    cubeVol ι r / 4 * (vol A - vol (closure (quiet A V c r))) ≤ transfer U V c r := by
  let L := closure (quiet A V c r)
  have he : vol (A \ L) = vol A - vol L :=
    measureReal_sdiff (quiet_sub hA V c r) isClosed_closure.measurableSet hA.measure_ne_top
  rw [←he]
  refine transfer_lower hU hV (hA.measurableSet.diff isClosed_closure.measurableSet)
    (fun _ hx => ha hx.1) (div_nonneg (cube_pos ι hr).le (by norm_num)) ?_
  intro x hx
  exact le_of_not_gt fun h => hx.2 (subset_closure ⟨hx.1,h.le⟩)

lemma exit_algebra {w X Y x y P Q : ℝ}
    (hw : 0 < w) (hb : 0 < b) (h₁ : b < 1)
    (hx : x ≤ X) (hy : y ≤ Y)
    (hl : w/4*(X-x) ≤ P) (hu : w/4*(Y-y) ≤ Q)
    (he : x+y+b/2*min x y ≤ X+Y) :
    w * b / 16 * min X Y ≤ P+Q := by
  have h : b/4 * min X Y ≤ X+Y-(x+y) := by
    have hm : min X Y ≤ min x y + (X+Y-(x+y)) := by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; linarith [min_le_left X Y]
      · rw [min_eq_right h]; linarith [min_le_right X Y]
    linarith [mul_le_mul_of_nonneg_left hm hb.le,
      mul_le_mul_of_nonneg_right h₁.le (by linarith : 0 ≤ X+Y-(x+y))]
  linarith [mul_le_mul_of_nonneg_left h hw.le]

theorem exit_volume (hU : IsCompact U) (hV : IsCompact V)
    (hA : IsCompact A) (hB : IsCompact B) (hAU : A ⊆ U) (hBV : B ⊆ V)
    (hr : 0 < r) (hs : δ ≤ 2*r) (h : (Fintype.card ι:ℝ) * δ ≤ r/2)
    (hc : ∀ x ∈ A, cube c r x ⊆ U ∪ V)
    (hC : IsCompact C) (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hv : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4) (hv' : vol C = vol A + vol B)
    (h₀ : 0 < b) (h₁ : b < 1) (ht : 4*b < δ) :
    cubeVol ι r * b / 16 * min (vol A) (vol B) ≤ transfer U V c r + transfer V U c r := by
  have he := quiet_volumes hU hV hr hs h hc hC hp ha hb hv hd h₀ h₁ ht
  rw [hv'] at he
  exact exit_algebra (cube_pos ι hr) h₀ h₁
    (measureReal_mono (quiet_sub hA V c r) hA.measure_ne_top)
    (measureReal_mono (quiet_sub hB U c r) hB.measure_ne_top)
    (quiet_lower hA hU hV hAU c hr) (quiet_lower hB hV hU hBV c hr) he

end
end BasisSampling.Geometry

-- FlowSum
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {α : Type} {K : α → Set (Space ι)} {r : ℝ} {c : Space ι}

def unionOf (K : α → Set (Space ι)) (S : Finset α) := ⋃ i ∈ S, K i

structure Tiles (K : α → Set (Space ι)) : Prop where
  compact : ∀ i, IsCompact (K i)
  separate : ∀ ⦃i j⦄, i ≠ j → AEDisjoint volume (K i) (K j)

lemma Tiles.closed_union (h : Tiles K) (S : Finset α) : IsCompact (unionOf K S) :=
  Finset.isCompact_biUnion S fun i _ => h.compact i

lemma Tiles.vol_union (h : Tiles K) (S : Finset α) :
    vol (unionOf K S) = ∑ i ∈ S, vol (K i) := by
  apply measureReal_biUnion_finset₀
  · exact fun _ _ _ _ hn => h.separate hn
  · exact fun i _ => (h.compact i).measurableSet.nullMeasurableSet
  · exact fun i _ => (h.compact i).measure_ne_top

lemma Tiles.sum_right (h : Tiles K) (ha : IsCompact A) (S : Finset α) (c : Space ι) (r : ℝ) :
    transfer A (unionOf K S) c r = ∑ i ∈ S, transfer A (K i) c r := by
  have he : pairs A (unionOf K S) c r = ⋃ i ∈ S, pairs A (K i) c r := by
    ext z
    constructor
    · rintro ⟨⟨hx,hy⟩,hp⟩
      obtain ⟨i,hi,hk⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨i,hi,⟨hx,hk⟩,hp⟩
    · intro hz
      obtain ⟨i,hi,⟨hx,hy⟩,hp⟩ := mem_iUnion₂.mp hz
      exact ⟨⟨hx,mem_iUnion₂.mpr ⟨i,hi,hy⟩⟩,hp⟩
  have hd {i j : α} (hn : i ≠ j) :
      AEDisjoint (productVolume ι) (pairs A (K i) c r) (pairs A (K j) c r) := by
    have hz : volume (K i ∩ K j) = 0 := h.separate hn
    have hu : productVolume ι (A ×ˢ (K i ∩ K j)) = 0 := by
      rw [productVolume,Measure.prod_prod,hz,mul_zero]
    apply measure_mono_null _ hu
    intro z hx
    exact ⟨hx.1.1.1,hx.1.1.2,hx.2.1.2⟩
  unfold transfer
  rw [he]
  exact measureReal_biUnion_finset₀ (fun _ _ _ _ hn => hd hn)
    (fun i _ => (pairs_compact ha (h.compact i) c r).measurableSet.nullMeasurableSet)
    (fun i _ => (pairs_compact ha (h.compact i) c r).measure_ne_top)

lemma Tiles.sum_left (h : Tiles K) (ha : IsCompact A) (S : Finset α) (c : Space ι) (r : ℝ) :
    transfer (unionOf K S) A c r = ∑ i ∈ S, transfer (K i) A c r := by
  rw [transfer_reverse (h.closed_union S) ha,h.sum_right ha]
  exact Finset.sum_congr rfl fun i _ => (transfer_reverse (h.compact i) ha c r).symm

def joint (K : α → Set (Space ι)) (c : Space ι) (r : ℝ) (i j : α) :=
  transfer (K i) (K j) c r + transfer (K j) (K i) c r

lemma joint_symm (K : α → Set (Space ι)) (c : Space ι) (r : ℝ) (i j : α) :
    joint K c r i j = joint K c r j i := add_comm _ _

theorem Tiles.cross (h : Tiles K) (S T : Finset α) (c : Space ι) (r : ℝ) :
    ∑ i ∈ S, ∑ j ∈ T, joint K c r i j =
      transfer (unionOf K S) (unionOf K T) c r + transfer (unionOf K T) (unionOf K S) c r := by
  rw [h.sum_left (h.closed_union T),h.sum_right (h.closed_union T),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.sum_right (h.compact i),h.sum_left (h.compact i),←Finset.sum_add_distrib]
  rfl

theorem Tiles.row_bound [Fintype α] (h : Tiles K) (c : Space ι) (hr : 0 ≤ r) (i : α) :
    ∑ j, joint K c r i j ≤ 2 * vol (K i) * cubeVol ι r := by
  unfold joint
  rw [Finset.sum_add_distrib,←h.sum_right (h.compact i),←h.sum_left (h.compact i),
    transfer_reverse (h.closed_union _) (h.compact i)]
  have he := add_le_add (transfer_upper (h.compact i) (h.closed_union Finset.univ) c hr)
    (transfer_upper (h.compact i) (h.closed_union Finset.univ) (-c) hr)
  exact he.trans_eq (by ring)

end
end BasisSampling.Geometry

-- NormalizeFlow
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

-- ScaledBody
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def shrink (s : ℝ) (H : Set (Space ι)) := (fun x => s • x) '' H

omit [Fintype ι] in
lemma shrink_compact (ha : IsCompact A) (s : ℝ) : IsCompact (shrink s A) :=
  ha.image (by fun_prop)

omit [Fintype ι] in
lemma shrink_convex (ha : Convex ℝ A) (s : ℝ) : Convex ℝ (shrink s A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b h₁ h₂ he
  refine ⟨a • x + b • y,ha hx hy h₁ h₂ he,?_⟩
  dsimp
  rw [smul_add,smul_comm s a,smul_comm s b]

omit [Fintype ι] in
lemma shrink_mono (h : A ⊆ B) (s : ℝ) : shrink s A ⊆ shrink s B := image_mono h

omit [Fintype ι] in
lemma shrink_subset (ha : Convex ℝ A) (hz : 0 ∈ A) {s : ℝ} (hl : 0 ≤ s) (hu : s ≤ 1) :
    shrink s A ⊆ A := by
  rintro _ ⟨x,hx,rfl⟩
  simpa using ha hx hz hl (sub_nonneg.mpr hu) (add_sub_cancel _ _)

lemma shrink_vol {s : ℝ} (hs : 0 ≤ s) (A : Set (Space ι)) :
    vol (shrink s A) = s ^ Fintype.card ι * vol A := by
  have he := Measure.addHaar_smul_of_nonneg volume hs A
  change volume (shrink s A) = _ at he
  rw [vol,measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [Space,vol,measureReal_def]

structure Shape (H : Set (Space ι)) : Prop where
  compact : IsCompact H
  positive : 0 < vol H
  convex : Convex ℝ H
  bound : ∀ x ∈ H, ∀ i, |x i| ≤ 2
  inside : ∀ z : Space ι, (∀ i, 0 ≤ z i) → (∑ i, z i) ≤ 1 → z ∈ H

lemma Shape.zero (h : Shape A) : (0 : Space ι) ∈ A :=
  h.inside _ (by simp) (by simp)

lemma Shape.diameter (h : Shape A) (x : Space ι) (hx : x ∈ A)
    (y : Space ι) (hy : y ∈ A) (i : ι) : y i - x i ≤ 4 := by
  linarith [(abs_le.mp (h.bound x hx i)).1,(abs_le.mp (h.bound y hy i)).2]

variable {α : Type} {K : α → Set (Space ι)}

omit [Fintype ι] in
lemma shrink_region (ha : ∀ i, Convex ℝ (K i)) (hz : ∀ i, 0 ∈ K i)
    {s : ℝ} (hl : 0 ≤ s) (hu : s ≤ 1) (S : Finset α) :
    shrink s (unionOf K S) ⊆ unionOf K S := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,hi,shrink_subset (ha i) (hz i) hl hu ⟨x,he,rfl⟩⟩

end
end BasisSampling.Geometry

-- Displacements
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def step (d : ℝ) := 1/(2*d)
def factor (d : ℝ) := 1-step d
def radius (d : ℝ) := 1/(8*d^2)
def center (ι : Type) (d : ℝ) : Space ι := fun _ => 2 * radius d
def sep (d : ℝ) := 1/(16*d^3)
def gain (d : ℝ) := 1/(128*d^3)
def conduct (d : ℝ) := 1/(65536*d^3)

variable {d : ℝ}
lemma radius_pos (hd : 1 ≤ d) : 0 < radius d := by
  have ha : 0 < d := by linarith
  unfold radius
  positivity

lemma factor_bounds (hd : 1 ≤ d) : 0 ≤ factor d ∧ factor d ≤ 1 := by
  have ha : 0 < d := by linarith
  unfold factor step
  constructor
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  · exact sub_le_self _ (by positivity)

lemma core_fraction (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d) :
    1/2 ≤ factor d ^ Fintype.card ι := by
  have ha : 0 < d := by linarith
  have he : (Fintype.card ι:ℝ)*step d ≤ 1/2 := by
    rw [step,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [factor,sub_eq_add_neg]
  have hl := (factor_bounds hd).1
  unfold factor at hl
  exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -step d) _)

lemma constants (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d) :
    sep d ≤ 2*radius d ∧ (Fintype.card ι:ℝ) * sep d ≤ radius d / 2 ∧
    0 < gain d ∧ gain d < 1 ∧ 4 * gain d < sep d ∧
    0 < conduct d ∧ conduct d ≤ 1 ∧ conduct d = gain d/512 := by
  have ha : 0 < d := by linarith
  have h₃ : 1 ≤ d^3 := one_le_pow₀ hd
  unfold sep radius gain conduct
  refine ⟨?_,?_,by positivity,?_,?_,by positivity,?_,?_⟩ <;> field_simp <;> linarith

lemma Shape.cube_in (h : Shape A) (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d)
    {x : Space ι} (hx : x ∈ shrink (factor d) A) :
    cube (center ι d) (radius d) x ⊆ A := by
  have hd' : 0 < d := by linarith
  have ht : 0 < step d := by unfold step; positivity
  have hr := radius_pos hd
  have hf := (factor_bounds hd).1
  have eq : step d * (1/d) = 4*radius d := by
    unfold step radius
    field_simp
    ring
  intro z hz
  let w := fun i => (z i - x i) / step d
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ 1/d := by
    have hl := hz.1 i
    have hu := hz.2 i
    dsimp [center] at hl hu
    unfold w
    exact ⟨div_nonneg (by linarith) ht.le,(div_le_iff₀ ht).mpr (by linarith)⟩
  have hin : w ∈ A := by
    apply h.inside _ (fun i => (hw i).1)
    refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hw i).2)) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact (div_le_one hd').mpr hk
  obtain ⟨y,hy,he⟩ := hx
  have hz' : z = factor d • y + step d • w := by
    change factor d • y = x at he
    rw [he]
    funext i
    simp [w,mul_div_cancel₀ _ ht.ne']
  rw [hz']
  exact h.convex hy hin hf ht.le (sub_add_cancel _ _)

end
end BasisSampling.Geometry

-- CoreCut
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

variable {d : ℝ} {H U V : Set (Space ι)}

theorem cut_estimate (h : Shape H) (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d)
    (hU : IsCompact U) (hV : IsCompact V)
    (hc : H = U ∪ V) (hs : vol H = vol U + vol V) (hm : vol U ≤ vol V)
    (hu : shrink (factor d) U ⊆ U) (hv : shrink (factor d) V ⊆ V) :
    4 * conduct d * vol U * (2*cubeVol ι (radius d)) ≤
      transfer U V (center ι d) (radius d) + transfer V U (center ι d) (radius d) := by
  obtain ⟨hl,hh⟩ := factor_bounds hd
  obtain ⟨hs₁,hs₂,hg,hg',hg'',_,_,hφ⟩ := constants hd hk
  have ha := shrink_mono (show U ⊆ H by rw [hc]; exact subset_union_left) (factor d)
  have hb := shrink_mono (show V ⊆ H by rw [hc]; exact subset_union_right) (factor d)
  have he := shrink_subset h.convex h.zero hl hh
  have hb' : (0:ℝ) < factor d ^ Fintype.card ι :=
    lt_of_lt_of_le (by norm_num) (core_fraction hd hk)
  have hp : 0 < vol (shrink (factor d) H) := by
    rw [shrink_vol hl]
    exact mul_pos hb' h.positive
  have hv' : vol (shrink (factor d) H) = vol (shrink (factor d) U) + vol (shrink (factor d) V) := by
    rw [shrink_vol hl,shrink_vol hl,shrink_vol hl,hs,mul_add]
  have hu' (x : Space ι) (hx : x ∈ shrink (factor d) U) :
      cube (center ι d) (radius d) x ⊆ U ∪ V := by
    rw [←hc]
    exact h.cube_in hd hk (ha hx)
  have ht := exit_volume hU hV (shrink_compact hU _) (shrink_compact hV _) hu hv
    (radius_pos hd) hs₁ hs₂ hu' (shrink_compact h.compact _) hp ha hb
    (shrink_convex h.convex _) (fun x hx y hy => h.diameter x (he hx) y (he hy))
    hv' hg hg' hg''
  rw [shrink_vol hl,shrink_vol hl,min_eq_left (mul_le_mul_of_nonneg_left hm hb'.le)] at ht
  rw [hφ]
  have hw := cube_pos ι (radius_pos hd)
  have hm' : 0 ≤ vol U := measureReal_nonneg
  have hf := core_fraction hd hk
  refine le_trans ?_ ht
  have e := mul_le_mul_of_nonneg_right hf (show 0 ≤ cubeVol ι (radius d)*gain d*vol U by positivity)
  linarith [show 0 ≤ cubeVol ι (radius d)*gain d*vol U by positivity]

end
end BasisSampling.Geometry

-- TileFlow
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {α : Type} {K : α → Set (Space ι)} {r : ℝ} {c : Space ι}
open Atlas500.GroupC
variable [Fintype α] {μ : α → ℝ} {d : ℝ} {H : Set (Space ι)}

structure Partition (K : α → Set (Space ι)) (H : Set (Space ι)) (μ : α → ℝ)
    : Prop extends Tiles K where
  cover : H = unionOf K Finset.univ
  contract : ∀ i, Convex ℝ (K i)
  origin : ∀ i, 0 ∈ K i
  weights : ∀ i, vol (K i) = μ i * vol H

def cubeFlow (H : Set (Space ι)) (K : α → Set (Space ι)) (μ : α → ℝ) (d : ℝ) :=
  completed μ (joint K (center ι d) (radius d)) (2*vol H*cubeVol ι (radius d))

omit [Fintype ι] in
lemma halves (K : α → Set (Space ι)) (S : Finset α) :
    unionOf K Finset.univ = unionOf K S ∪ unionOf K Sᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    by_cases h : i ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr h,hi⟩)
  · rintro (h|h) <;> obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h <;>
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩

lemma Partition.mass (h : Partition K H μ) (S : Finset α) :
    vol (unionOf K S) = (∑ i ∈ S, μ i) * vol H := by
  rw [h.toTiles.vol_union,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h.weights i

theorem cube_conductance (p : law μ) (pos : ∀ i, 0 < μ i) (h : Shape H)
    (ht : Partition K H μ) (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d) :
    Walk.Flow μ (cubeFlow H K μ d) (conduct d) := by
  have hw := cube_pos ι (radius_pos hd)
  have hh := h.positive
  obtain ⟨_,_,_,_,_,h₀,h₁,_⟩ := constants hd hk
  unfold cubeFlow
  apply complete_flow p pos (by positivity) h₀ h₁ _ (joint_symm _ _ _)
  · intro i
    refine (ht.toTiles.row_bound _ (radius_pos hd).le i).trans_eq ?_
    rw [ht.weights]
    ring
  · intro S hm
    have hu := ht.mass S
    have hv := ht.mass Sᶜ
    have he := Finset.sum_add_sum_compl S μ
    rw [p.2] at he
    have ha : vol H = vol (unionOf K S) + vol (unionOf K Sᶜ) := by
      rw [hu,hv,←add_mul,he,one_mul]
    have hb : vol (unionOf K S) ≤ vol (unionOf K Sᶜ) := by
      rw [hu,hv]
      exact mul_le_mul_of_nonneg_right (by linarith) hh.le
    obtain ⟨hl,hh'⟩ := factor_bounds hd
    have core := cut_estimate h hd hk (ht.toTiles.closed_union S) (ht.toTiles.closed_union Sᶜ)
      (ht.cover.trans (halves K S)) ha hb (shrink_region ht.contract ht.origin hl hh' S)
      (shrink_region ht.contract ht.origin hl hh' Sᶜ)
    rw [ht.toTiles.cross]
    refine le_trans (le_of_eq ?_) core
    rw [hu]
    ring
  · exact fun _ _ => add_nonneg measureReal_nonneg measureReal_nonneg

end
end BasisSampling.Geometry

-- RoundedVolume
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry
variable {V : Square I p r}

def tiles (τ : Admissible I p r) (V : Square I p r) (σ : Admissible I p r) :=
  V.mulVec ⁻¹' cell σ τ

lemma preimage_eq (hn : V.det ≠ 0) (A : Set (Vector I p r)) :
    V.mulVec ⁻¹' A = V⁻¹.mulVec '' A := by
  ext x
  constructor
  · intro hx
    refine ⟨V.mulVec x,hx,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  · rintro ⟨y,hy,rfl⟩
    rw [Set.mem_preimage,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
    exact hy

lemma preimage_compact (hn : V.det ≠ 0) {A : Set (Vector I p r)} (ha : IsCompact A) :
    IsCompact (V.mulVec ⁻¹' A) := by
  rw [preimage_eq hn]
  exact ha.image (Matrix.toLin' V⁻¹).continuous_of_finiteDimensional

lemma preimage_volume (hn : V.det ≠ 0) (A : Set (Vector I p r)) :
    vol (V.mulVec ⁻¹' A) = |(V⁻¹).det| * vol A := by
  rw [preimage_eq hn,vol,measureReal_def,image_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

lemma convex_cell (σ τ : Admissible I p r) : Convex ℝ (cell σ τ) := by
  intro x hx y hy a b ha hb he
  refine ⟨convex_body τ hx.1 hy.1 ha hb he,fun i => ?_⟩
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))

lemma zero_cell (σ τ : Admissible I p r) : 0 ∈ cell σ τ := by
  constructor
  · intro υ
    simp [eval]
  · intro i
    simp

lemma tiling (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (hn : V.det ≠ 0) :
    Geometry.Partition (tiles τ V) (rounded τ V) (stationary I p r) := by
  refine ⟨⟨fun σ => preimage_compact hn (compact_cell hm hp hr σ τ),?_⟩,?_,?_,?_,?_⟩
  · intro σ υ hne
    change volume ((V.mulVec ⁻¹' cell σ τ) ∩ (V.mulVec ⁻¹' cell υ τ)) = 0
    have hz : volume (cell σ τ ∩ cell υ τ) = 0 := overlap_null hm hp τ hne
    rw [←Set.preimage_inter,preimage_eq hn,image_volume,hz,mul_zero]
  · rw [rounded,cover hm hp]
    simp [Set.preimage_iUnion,unionOf,tiles]
  · exact fun σ => (convex_cell σ τ).linear_preimage (Matrix.toLin' V)
  · intro σ
    simp [tiles,zero_cell]
  · intro σ
    rw [tiles,rounded,preimage_volume hn,preimage_volume hn,vol,vol,volume_cell hm hp hr,
      volume_body hm hp hr,stationary,orderLaw]
    have h := (partition_pos hm hp hr).ne'
    field_simp

lemma shape (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) : Shape (rounded τ (frame τ c)) := by
  have hc : IsCompact (rounded τ (frame τ c)) :=
    preimage_compact hn (compact_body hm hp hr τ)
  exact ⟨hc,(positive_simplex I p r).trans_le
    (measureReal_mono (inner hm hp hr τ c) hc.measure_ne_top),
    convex_rounded _ _,fun _ hx => outer hm hp hr τ hn hs hx,
    fun _ hz h => inner hm hp hr τ c ⟨hz,h⟩⟩

end Polar
end
end BasisSampling.Program

-- GeometricWalk
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry

def kernel (τ : Admissible I p r) (c : Choice I p r) :=
  cubeFlow (rounded τ (frame τ c)) (tiles τ (frame τ c)) (stationary I p r) (N p)

theorem flow (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) :
    Walk.Flow (stationary I p r) (kernel τ c) (inverseGap p : ℝ)⁻¹ := by
  have he : (inverseGap p : ℝ)⁻¹ = conduct (N p) := by
    simp [conduct,inverseGap,one_div]
  rw [he]
  refine cube_conductance (stationary_law hm hp hr) ?_ (shape hm hp hr τ c hn hs)
    (tiling hm hp hr τ hn) ?_ ?_
  · intro σ
    exact div_pos (weight_pos hm hp hr σ.property) (partition_pos hm hp hr)
  · have h : 1 ≤ N p := by unfold N; omega
    exact_mod_cast h
  · exact_mod_cast axis_size I p r

theorem walk_exists (hm : matroid I) (hp : Promised I p) :
    let r := chainOrder I p
    let τ := BitsDraw.ref I p r
    ∃ (k : ℕ) (c : Choice I p r), Updates τ k c ∧ k ≤ 3 * N p^2 ∧
      Walk.Flow (stationary I p r) (kernel τ c) (inverseGap p : ℝ)⁻¹ := by
  intro r τ
  have hr : MaxChain I p r := maximal_order hm hp
  obtain ⟨k,c,hc,hk,hn,hs,_⟩ := conditioning hm hp hr τ
  exact ⟨k,c,hc,hk,flow hm hp hr τ c hn hs⟩

theorem walk_accuracy (hm : matroid I) (hp : Promised I p) :
    let r := chainOrder I p
    let τ := BitsDraw.ref I p r
    let μ := stationary I p r
    ∃ c : Choice I p r, ∀ (v : Admissible I p r → ℝ), law v → ∀ q : ℕ,
      let ν := Walk.iterate μ (kernel τ c) v (stepsNeeded p q)
      let d := Walk.dyad q
      (∀ σ, |ν σ - μ σ| ≤ d * μ σ) ∧ law (residual μ ν d) ∧
        ∀ σ, (1-d)*ν σ + d * residual μ ν d σ = μ σ := by
  obtain ⟨_,c,_,_,h⟩ := walk_exists hm hp
  exact ⟨c,fun _ hv q => order_correction hm hp (maximal_order hm hp) h le_rfl hv q⟩

end Polar
end
end BasisSampling.Program

-- RationalForms
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

def RatVal (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

namespace RatVal
variable {x y : ℝ}
lemma nat (n : ℕ) : RatVal n := ⟨n,by simp⟩
lemma zero : RatVal 0 := ⟨0,by simp⟩
lemma one : RatVal 1 := ⟨1,by simp⟩
lemma add (hx : RatVal x) (hy : RatVal y) : RatVal (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩
lemma neg (hx : RatVal x) : RatVal (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,by simp⟩
lemma sub (hx : RatVal x) (hy : RatVal y) : RatVal (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma mul (hx : RatVal x) (hy : RatVal y) : RatVal (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩
lemma inv (hx : RatVal x) : RatVal x⁻¹ := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a⁻¹,by simp⟩
lemma div (hx : RatVal x) (hy : RatVal y) : RatVal (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv
lemma pow (hx : RatVal x) (n : ℕ) : RatVal (x^n) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^n,by simp⟩
lemma sum (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, RatVal (f i)) :
    RatVal (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
lemma prod (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, RatVal (f i)) :
    RatVal (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
end RatVal

abbrev Form (ι : Type) := Space ι → ℝ

inductive Aff : Form ι → Prop where
  | const {c : ℝ} (hc : RatVal c) : Aff (fun _ => c)
  | proj (i : ι) : Aff (fun x => x i)
  | add {f g : Form ι} (hf : Aff f) (hg : Aff g) : Aff (fun x => f x + g x)
  | mul {c : ℝ} {f : Form ι} (hc : RatVal c) (hf : Aff f) : Aff (fun x => c * f x)

inductive Poly : Form ι → Prop where
  | aff {f : Form ι} (hf : Aff f) : Poly f
  | add {f g : Form ι} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x)
  | mul {f g : Form ι} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x)

variable {f g : Form ι}
lemma Aff.cont (hf : Aff f) : Continuous f := by
  induction hf with
  | const _ => exact continuous_const
  | proj i => exact continuous_apply _
  | add _ _ h k => exact h.add k
  | mul _ _ h => exact continuous_const.mul h

lemma Aff.value (hf : Aff f) {x : Space ι} (hx : ∀ i, RatVal (x i)) : RatVal (f x) := by
  induction hf with
  | const h => exact h
  | proj i => exact hx i
  | add _ _ h k => exact h.add k
  | mul c _ h => exact c.mul h

lemma Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (Aff.mul RatVal.one.neg hg)

lemma Aff.subst (hf : Aff f) (v : Space κ → Space ι) (hv : ∀ i, Aff (fun y => v y i)) :
    Aff (fun y => f (v y)) := by
  induction hf with
  | const c => exact .const c
  | proj i => exact hv i
  | add _ _ h k => exact h.add k
  | mul c _ h => exact .mul c h

lemma Poly.cont (hf : Poly f) : Continuous f := by
  induction hf with
  | aff h => exact h.cont
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Poly.value (hf : Poly f) {x : Space ι} (hx : ∀ i, RatVal (x i)) : RatVal (f x) := by
  induction hf with
  | aff h => exact h.value hx
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Poly.pow (hf : Poly f) (n : ℕ) : Poly (fun x => (f x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .aff (.const RatVal.one)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Exact
end
end BasisSampling.Geometry

-- RationalRegion
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

def Region (A : Set (Space ι)) : Prop :=
  ∃ L : Finset (Form ι), (∀ f ∈ L, Aff f) ∧ ∀ x, x ∈ A ↔ ∀ f ∈ L, 0 ≤ f x

variable {A B : Set (Space ι)} {f g : Form ι}
lemma Region.preimage (ha : Region A) (v : Space κ → Space ι) (hv : ∀ i, Aff (fun y => v y i)) :
    Region (v ⁻¹' A) := by
  obtain ⟨L,hL,hA⟩ := ha
  refine ⟨L.image (fun f y => f (v y)),?_,?_⟩
  · intro l hl
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
    exact (hL f hf).subst v hv
  · intro y
    simp [hA]

lemma Region.inter (ha : Region A) (hb : Region B) : Region (A ∩ B) := by
  obtain ⟨L,hL,hA⟩ := ha
  obtain ⟨R,hR,hB⟩ := hb
  refine ⟨L ∪ R,?_,?_⟩
  · intro f hf
    exact (Finset.mem_union.mp hf).elim (hL f) (hR f)
  · intro x
    simp only [Set.mem_inter_iff,hA,hB,Finset.mem_union]
    grind

lemma Region.half (hf : Aff f) : Region {x | 0 ≤ f x} :=
  ⟨{f},by simpa using hf,by simp⟩

lemma Region.all [Fintype κ] {P : κ → Set (Space ι)} (h : ∀ j, Region (P j)) :
    Region (⋂ j, P j) := by
  choose L hL hP using h
  refine ⟨Finset.univ.biUnion L,?_,?_⟩
  · intro f hf
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hf
    exact hL j _ hj
  · intro x
    simp [hP]
    grind

lemma Aff.linear (h : Aff f) : ∃ L : Space ι →ₗ[ℝ] ℝ, ∀ x, f x = L x + f 0 := by
  induction h with
  | const _ => exact ⟨0,by simp⟩
  | proj i => exact ⟨LinearMap.proj i,by simp⟩
  | @add f g _ _ ih ih' =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨R,hR⟩ := ih'
    refine ⟨L+R,fun x => ?_⟩
    dsimp only
    rw [hL x,hR x,LinearMap.add_apply]
    ring
  | @mul c f _ _ ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨c • L,fun x => ?_⟩
    dsimp only
    rw [hL x,LinearMap.smul_apply,smul_eq_mul,mul_add]

lemma Aff.null [Fintype ι] (h : Aff f) (hn : ∃ x, f x ≠ 0) :
    volume {x | f x = 0} = 0 := by
  by_cases he : ∃ z, f z = 0
  · obtain ⟨z,hz⟩ := he
    obtain ⟨L,hL⟩ := h.linear
    rw [←measure_preimage_add_right volume z]
    have eq (x) : f (x+z) = L x := by rw [hL,map_add,add_assoc,←hL,hz,add_zero]
    have hu : (fun x => x+z) ⁻¹' {x | f x = 0} = (LinearMap.ker L : Set (Space ι)) := by
      ext x
      simp only [Set.mem_preimage,mem_ofPred_eq,eq,SetLike.mem_coe,LinearMap.mem_ker]
    rw [hu]
    apply Measure.addHaar_submodule
    intro ht
    obtain ⟨x,hx⟩ := hn
    have hh : x-z ∈ LinearMap.ker L := by rw [ht]; exact Submodule.mem_top
    exact hx (by simpa [sub_add_cancel] using (eq (x-z)).trans (LinearMap.mem_ker.mp hh))
  · have hh : {x | f x = 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => he ⟨x,hx⟩
    rw [hh,measure_empty]

lemma Aff.no_tie [Fintype ι] (hf : Aff f) (hg : Aff g) (hne : f ≠ g) :
    ∀ᵐ x ∂volume, f x ≠ g x := by
  have hn : ∃ x, f x - g x ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact ⟨x,sub_ne_zero.mpr hx⟩
  rw [ae_iff]
  simpa [sub_eq_zero] using (hf.sub hg).null hn

end Exact
end
end BasisSampling.Geometry

-- RationalFibers
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

abbrev Vec (n : ℕ) := Space (Fin n)
def put (t : ℝ) (y : Vec n) : Vec (n+1) :=
  Fin.cons (α:=fun _ => ℝ) t y

@[simp] lemma put_zero (t : ℝ) (y : Vec n) : put t y 0 = t := by simp [put]
@[simp] lemma put_succ (t : ℝ) (y : Vec n) (i : Fin n) : put t y i.succ = y i := by simp [put]

def slice (P : Set (Vec (n+1))) (y : Vec n) := {t | put t y ∈ P}
def onGraph (P : Set (Vec (n+1))) (f : Form (Fin n)) := {y | put (f y) y ∈ P}

lemma graph_region {P : Set (Vec (n+1))} (hp : Region P) {f : Form (Fin n)} (hf : Aff f) :
    Region (onGraph P f) := by
  refine hp.preimage (fun y => put (f y) y) ?_
  intro i
  cases i using Fin.cases with
  | zero => simp only [put_zero]; exact hf
  | succ i => simp only [put_succ]; exact .proj i

lemma graph_compact {P : Set (Vec (n+1))} (hp : IsCompact P) {f : Form (Fin n)} (hf : Aff f) :
    IsCompact (onGraph P f) := by
  have hc : Continuous (fun y => put (f y) y) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [put_zero]; exact hf.cont
    | succ i => simp only [put_succ]; exact continuous_apply _
  let drop : Vec (n+1) → Vec n := fun x j => x j.succ
  refine (hp.image (show Continuous drop from continuous_pi fun i => continuous_apply i.succ)).of_isClosed_subset
    (hp.isClosed.preimage hc) ?_
  intro y hy
  exact ⟨_,hy,by funext i; exact put_succ (f y) y i⟩

lemma Aff.split {f : Form (Fin (n+1))} (hf : Aff f) :
    ∃ (a : ℝ) (g : Form (Fin n)), RatVal a ∧ Aff g ∧ ∀ t y, f (put t y) = a*t + g y := by
  induction hf with
  | @const c hc => exact ⟨0,fun _ => c,.zero,.const hc,by simp⟩
  | proj i =>
    cases i using Fin.cases with
    | zero => exact ⟨1,fun _ => 0,.one,.const .zero,by simp⟩
    | succ i => exact ⟨0,fun y => y i,.zero,.proj i,by simp⟩
  | add _ _ h k =>
    obtain ⟨a,g,ha,hg,he⟩ := h
    obtain ⟨b,v,hb,hv,he'⟩ := k
    exact ⟨a+b,fun y => g y+v y,ha.add hb,hg.add hv,by intros; simp only [he,he']; ring⟩
  | @mul c _ hc _ h =>
    obtain ⟨a,g,ha,hg,he⟩ := h
    exact ⟨c*a,fun y => c*g y,hc.mul ha,.mul hc hg,by intros; simp only [he]; ring⟩

def Bounds (L R : Finset (Form (Fin n))) (y : Vec n) (t : ℝ) :=
  (∀ f ∈ L, f y ≤ t) ∧ (∀ f ∈ R, t ≤ f y)

lemma restrict_one {f : Form (Fin (n+1))} (hf : Aff f) :
    ∃ L R : Finset (Form (Fin n)), (∀ g ∈ L, Aff g) ∧ (∀ g ∈ R, Aff g) ∧
      ∀ y u, 0 ≤ f (put u y) → ∀ t, 0 ≤ f (put t y) ↔ Bounds L R y t := by
  obtain ⟨a,g,ha,hg,he⟩ := hf.split
  let v : Form (Fin n) := fun y => (-a⁻¹)*g y
  have hv : Aff v := .mul ha.inv.neg hg
  have eq (y : Vec n) : a ≠ 0 → a*v y = -g y := by
    intro h
    simp [v,h]
  rcases lt_trichotomy a 0 with h|h|h
  · refine ⟨∅,{v},by simp,by simpa using hv,fun y _ _ t => ?_⟩
    simp [he,Bounds]
    constructor
    · intro H
      by_contra! h'
      nlinarith [eq y h.ne,mul_lt_mul_of_neg_left h' h]
    · intro H
      nlinarith [eq y h.ne,mul_le_mul_of_nonpos_left H h.le]
  · exact ⟨∅,∅,by simp,by simp,by simp [he,h,Bounds]⟩
  · refine ⟨{v},∅,by simpa using hv,by simp,fun y _ _ t => ?_⟩
    simp [he,Bounds]
    constructor
    · intro H
      by_contra! h'
      nlinarith [eq y h.ne',mul_lt_mul_of_pos_left h' h]
    · intro H
      nlinarith [eq y h.ne',mul_le_mul_of_nonneg_left H h.le]

end Exact
end
end BasisSampling.Geometry

-- EndpointLists
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

lemma combine_constraints (L : Finset (Form (Fin (n+1)))) (h : ∀ f ∈ L, Aff f) :
    ∃ B T : Finset (Form (Fin n)), (∀ g ∈ B, Aff g) ∧ (∀ g ∈ T, Aff g) ∧
      ∀ y u, (∀ f ∈ L, 0 ≤ f (put u y)) → ∀ t,
        (∀ f ∈ L, 0 ≤ f (put t y)) ↔ Bounds B T y t := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [Bounds]⟩
  | @insert f L hn ih =>
    obtain ⟨B,T,hB,hT,he⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
    obtain ⟨B',T',hB',hT',he'⟩ := restrict_one (h f (by simp))
    refine ⟨B ∪ B',T ∪ T',fun g hg => (Finset.mem_union.mp hg).elim (hB g) (hB' g),
      fun g hg => (Finset.mem_union.mp hg).elim (hT g) (hT' g),?_⟩
    intro y u hu t
    rw [Finset.forall_mem_insert] at hu ⊢
    rw [he y u hu.2 t,he' y u hu.1 t]
    unfold Bounds
    simp only [Finset.mem_union]
    grind

structure Endpoints (P : Set (Vec (n+1))) (L R : Finset (Form (Fin n))) : Prop where
  left : L.Nonempty
  right : R.Nonempty
  affL : ∀ f ∈ L, Aff f
  affR : ∀ f ∈ R, Aff f
  describes : ∀ y, (slice P y).Nonempty → ∀ t, t ∈ slice P y ↔ Bounds L R y t

theorem endpoints {P : Set (Vec (n+1))} (hp : Region P) (hc : IsCompact P) :
    ∃ L R, Endpoints P L R := by
  obtain ⟨K,hK,hs⟩ := hp
  obtain ⟨B,T,hB,hT,he⟩ := combine_constraints K hK
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuous_apply (0 : Fin (n+1))).continuousOn
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let L : Form (Fin n) := fun _ => -(m:ℝ)
  let R : Form (Fin n) := fun _ => (m:ℝ)
  refine ⟨insert L B,insert R T,Finset.insert_nonempty _ _,Finset.insert_nonempty _ _,?_,?_,?_⟩
  · rw [Finset.forall_mem_insert]
    exact ⟨.const (RatVal.nat m).neg,hB⟩
  · rw [Finset.forall_mem_insert]
    exact ⟨.const (RatVal.nat m),hT⟩
  · rintro y ⟨u,hu⟩ t
    have hh : t ∈ slice P y ↔ Bounds B T y t :=
      (hs _).trans (he y u ((hs _).mp hu) t)
    simp only [Bounds,Finset.forall_mem_insert] at hh ⊢
    constructor
    · intro ht
      have h := (hC (put t y) ht).trans hm.le
      rw [Real.norm_eq_abs,put_zero] at h
      exact ⟨⟨(abs_le.mp h).1,(hh.mp ht).1⟩,⟨(abs_le.mp h).2,(hh.mp ht).2⟩⟩
    · exact fun h => hh.mpr ⟨h.1.2,h.2.2⟩

def DistinctAt (L : Finset (Form (Fin n))) (y : Vec n) :=
  ∀ f ∈ L, ∀ g ∈ L, f ≠ g → f y ≠ g y

lemma ae_distinct (L : Finset (Form (Fin n))) (h : ∀ f ∈ L, Aff f) :
    ∀ᵐ y ∂volume, DistinctAt L y := by
  unfold DistinctAt
  apply (ae_ball_iff L.countable_toSet).mpr
  intro f hf
  apply (ae_ball_iff L.countable_toSet).mpr
  intro g hg
  by_cases hn : f = g
  · exact ae_of_all _ fun _ he => (he hn).elim
  · filter_upwards [(h f hf).no_tie (h g hg) hn] with y hy
    exact fun _ => hy

end Exact
end
end BasisSampling.Geometry

-- FiberMoment
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

def boundaryTerm (P : Set (Vec (n+1))) (k : ℕ) (g f : Form (Fin n)) (y : Vec n) :=
  (onGraph P f).indicator (fun z => (f z)^(k+1)/((k:ℝ)+1) * g z) y

variable {P : Set (Vec (n+1))} {L R : Finset (Form (Fin n))} {y : Vec n}

lemma boundary_unique (k : ℕ) (g : Form (Fin n)) {f : Form (Fin n)} (hf : f ∈ L)
    (hy : f y ∈ slice P y) (hd : DistinctAt L y)
    (hu : ∀ q ∈ L, q y ∈ slice P y → q y = f y) :
    ∑ q ∈ L, boundaryTerm P k g q y = (f y)^(k+1) / ((k:ℝ)+1) * g y := by
  rw [Finset.sum_eq_single_of_mem f hf]
  · exact indicator_of_mem (show y ∈ onGraph P f from hy) _
  · intro q hq hn
    exact indicator_of_notMem (show y ∉ onGraph P q from
      fun h => hd q hq f hf hn (hu q hq h)) _

theorem fiber_moment (he : Endpoints P L R) (k : ℕ) (g : Form (Fin n))
    (hl : DistinctAt L y) (hr : DistinctAt R y) :
    (∫ t in slice P y, t^k * g y) =
      (∑ q ∈ R, boundaryTerm P k g q y) - ∑ q ∈ L, boundaryTerm P k g q y := by
  by_cases hn : (slice P y).Nonempty
  · obtain ⟨l,hL,hmax⟩ := L.exists_max_image (fun f => f y) he.left
    obtain ⟨u,hR,hmin⟩ := R.exists_min_image (fun f => f y) he.right
    have hh : slice P y = Icc (l y) (u y) := by
      ext t
      rw [he.describes y hn t]
      exact ⟨fun h => ⟨h.1 _ hL,h.2 _ hR⟩,fun h => ⟨fun f hf => (hmax f hf).trans h.1,
        fun f hf => h.2.trans (hmin f hf)⟩⟩
    have h : l y ≤ u y := Set.nonempty_Icc.mp (hh ▸ hn)
    have h₁ := boundary_unique k g hL (P:=P) (y:=y) (by rw [hh]; exact left_mem_Icc.mpr h) hl
      (fun q hq h' => le_antisymm (hmax q hq) (((he.describes y hn _).mp h').1 _ hL))
    have h₂ := boundary_unique k g hR (P:=P) (y:=y) (by rw [hh]; exact right_mem_Icc.mpr h) hr
      (fun q hq h' => le_antisymm (((he.describes y hn _).mp h').2 _ hR) (hmin q hq))
    rw [h₂,h₁,hh,integral_mul_const,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h,
      integral_pow]
    ring
  · have hz (q : Form (Fin n)) : boundaryTerm P k g q y = 0 :=
      indicator_of_notMem (show y ∉ onGraph P q from fun h => hn ⟨q y,h⟩) _
    simp [Set.not_nonempty_iff_eq_empty.mp hn,hz]

end Exact
end
end BasisSampling.Geometry

-- MomentStep
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

def RationalMoments (ι : Type) [Fintype ι] :=
  ∀ P : Set (Space ι), Region P → IsCompact P →
    ∀ f : Form ι, Poly f → RatVal (∫ x in P, f x)

variable {P : Set (Vec (n+1))}

lemma continuous_put (y : Vec n) : Continuous (fun t => put t y) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp; exact continuous_id
  | succ i => simp; exact continuous_const

lemma fubini_head (hc : IsCompact P) {f : Form (Fin (n+1))} (hf : Continuous f) :
    (∫ x in P, f x) = ∫ y, ∫ t in slice P y, f (put t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hm : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he (t : ℝ) (y : Vec n) : e (t,y) = put t y := by
    funext j
    unfold e
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_zero]
    rfl
  have hi : Integrable (P.indicator f) :=
    (hf.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet
  have hj := hm.integrable_comp_of_integrable hi
  rw [←integral_indicator hc.measurableSet,←hm.integral_comp' (P.indicator f)]
  refine (integral_prod_symm (P.indicator f ∘ e) hj).trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hs : MeasurableSet (slice P y) := hc.measurableSet.preimage (continuous_put y).measurable
  dsimp only
  rw [←integral_indicator hs]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  by_cases hx : put t y ∈ P <;> simp [Function.comp_apply,he,indicator,slice,hx]

lemma boundary_poly {g f : Form (Fin n)} (hg : Poly g) (hf : Aff f) (k : ℕ) :
    Poly (fun y => (f y)^(k+1)/((k:ℝ)+1) * g y) := by
  simp only [div_eq_mul_inv]
  exact ((Poly.pow (.aff hf) _).mul (.aff (.const (((RatVal.nat k).add .one).inv)))).mul hg

lemma boundary_integrable (hc : IsCompact P) {g f : Form (Fin n)} (hg : Poly g)
    (hf : Aff f) (k : ℕ) : Integrable (boundaryTerm P k g f) :=
  ((boundary_poly hg hf k).cont.continuousOn.integrableOn_compact
    (graph_compact hc hf)).integrable_indicator (graph_compact hc hf).measurableSet

lemma sum_rational (ih : RationalMoments (Fin n)) (hp : Region P) (hc : IsCompact P)
    {g : Form (Fin n)} (hg : Poly g) (k : ℕ) {L : Finset (Form (Fin n))}
    (hL : ∀ f ∈ L, Aff f) :
    RatVal (∫ y, ∑ f ∈ L, boundaryTerm P k g f y) := by
  have hi (f) (hf : f ∈ L) := boundary_integrable hc hg (hL f hf) k
  rw [integral_finsetSum L hi]
  apply RatVal.sum
  intro f hf
  unfold boundaryTerm
  rw [integral_indicator (graph_compact hc (hL _ hf)).measurableSet]
  exact ih _ (graph_region hp (hL _ hf)) (graph_compact hc (hL _ hf)) _ (boundary_poly hg (hL _ hf) k)

theorem moment_step (ih : RationalMoments (Fin n)) (hp : Region P) (hc : IsCompact P)
    {g : Form (Fin n)} (hg : Poly g) (k : ℕ) :
    RatVal (∫ y, ∫ t in slice P y, t^k * g y) := by
  obtain ⟨L,R,he⟩ := endpoints hp hc
  have eq : (fun y => ∫ t in slice P y, t^k * g y) =ᵐ[volume]
      (fun y => (∑ f ∈ R, boundaryTerm P k g f y) - ∑ f ∈ L, boundaryTerm P k g f y) := by
    filter_upwards [ae_distinct L he.affL,ae_distinct R he.affR] with y hL hR
    exact fiber_moment he k g hL hR
  rw [integral_congr_ae eq,integral_sub
    (integrable_finsetSum R fun f hf => boundary_integrable hc hg (he.affR f hf) k)
    (integrable_finsetSum L fun f hf => boundary_integrable hc hg (he.affL f hf) k)]
  exact (sum_rational ih hp hc hg k he.affR).sub (sum_rational ih hp hc hg k he.affL)

end Exact
end
end BasisSampling.Geometry

-- RationalMoments
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ

def powerTerm (k : ℕ) (g : Form (Fin n)) (x : Vec (n+1)) :=
  x 0 ^ k * g (tail x)

inductive Expanded : Form (Fin (n+1)) → Prop where
  | term (k : ℕ) {g : Form (Fin n)} (hg : Poly g) : Expanded (powerTerm k g)
  | add {f g : Form (Fin (n+1))} (hf : Expanded f) (hg : Expanded g) :
      Expanded (fun x => f x + g x)

variable {f g : Form (Fin (n+1))}
lemma Expanded.cont (h : Expanded f) : Continuous f := by
  induction h with
  | @term k g hg =>
    exact ((continuous_apply _).pow _).mul
      (hg.cont.comp (show Continuous (@tail n) from continuous_pi fun i => continuous_apply i.succ))
  | add _ _ h k => exact h.add k

lemma Expanded.mul_term (hf : Expanded f) (k : ℕ) {w : Form (Fin n)} (hw : Poly w) :
    Expanded (fun x => f x * powerTerm k w x) := by
  induction hf with
  | @term l u hu =>
    have he : (fun x => powerTerm l u x * powerTerm k w x) =
        powerTerm (l+k) (fun y => u y * w y) := by
      funext x
      simp only [powerTerm,pow_add]
      ring
    rw [he]
    exact .term _ (hu.mul hw)
  | add _ _ h k =>
    simp only [add_mul]
    exact .add h k

lemma Expanded.mul (hf : Expanded f) (hg : Expanded g) :
    Expanded (fun x => f x * g x) := by
  induction hg with
  | term k h => exact hf.mul_term k h
  | add _ _ h k =>
    simp only [mul_add]
    exact .add h k

lemma Poly.expand (h : Poly f) : Expanded f := by
  induction h with
  | @aff g hg =>
    obtain ⟨a,u,ha,hu,he⟩ := hg.split
    have hh : g = fun x => powerTerm 1 (fun _ => a) x + powerTerm 0 u x := by
      funext x
      have hx : put (x 0) (tail x) = x := by
        funext i
        cases i using Fin.cases with
        | zero => rw [put_zero]
        | succ j => rw [put_succ]; rfl
      have h := he (x 0) (tail x)
      rw [hx] at h
      simpa only [powerTerm,pow_zero,pow_one,one_mul,mul_comm a] using h
    rw [hh]
    exact .add (.term 1 (.aff (.const ha))) (.term 0 (.aff hu))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem dimension_step (ih : RationalMoments (Fin n)) : RationalMoments (Fin (n+1)) := by
  intro P hp hc f hf
  have he := hf.expand
  clear hf
  induction he with
  | @term k g hg =>
    have he (t : ℝ) (y : Vec n) : powerTerm k g (put t y) = t^k * g y := by
      have h : tail (put t y) = y := funext (fun i => put_succ _ _ _)
      rw [powerTerm,h,put_zero]
    rw [fubini_head hc (Expanded.term k hg).cont]
    simp_rw [he]
    exact moment_step ih hp hc hg k
  | add hf hg h k =>
    rw [integral_add (hf.cont.continuousOn.integrableOn_compact hc)
      (hg.cont.continuousOn.integrableOn_compact hc)]
    exact h.add k

theorem moments (n : ℕ) : RationalMoments (Fin n) := by
  induction n with
  | zero =>
    intro P _ _ f hf
    rcases P.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simpa [h] using RatVal.zero
    have hp : P = univ := eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    have he : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
    rw [hp,setIntegral_univ,he,integral_const]
    have hv : (volume : Measure (Vec 0)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = _
      simp
    rw [measureReal_def,hv,ENNReal.toReal_one,one_smul]
    exact hf.value (fun i => Fin.elim0 i)
  | succ n ih => exact dimension_step ih

end Exact
end
end BasisSampling.Geometry

-- RationalVolume
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

lemma compact_pull {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β] (e : α ≃ᵐ β)
    (h : Continuous e.symm) {A : Set β} (ha : IsCompact A) : IsCompact (e ⁻¹' A) := by
  have he : e ⁻¹' A = e.symm '' A := by
    ext x
    exact ⟨fun hx => ⟨_,hx,e.symm_apply_apply _⟩,by
      rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  rw [he]
  exact ha.image h

theorem volume_rational [Fintype ι] {A : Set (Space ι)} (hA : Region A) (hc : IsCompact A) :
    RatVal (vol A) := by
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e
  have hm : MeasurePreserving g.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) e).symm
  have he (y : Vec m) (i : ι) : g.symm y i = y (e i) := rfl
  have ho : Continuous g := by
    apply continuous_pi
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have eq (x : Space ι) : g x (e i) = x i := by rw [←he (g x) i,g.symm_apply_apply]
    simp_rw [eq]
    exact continuous_apply _
  have ht : Region (g.symm ⁻¹' A) := hA.preimage g.symm (fun i => Aff.proj (e i))
  have hk := compact_pull g.symm ho hc
  have hi := moments m _ ht hk (fun _ => 1) (.aff (.const RatVal.one))
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    hm.measure_preimage hc.measurableSet.nullMeasurableSet] at hi
  exact hi

variable [Fintype ι]
def pullPairs (A B : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)) ⁻¹' pairs A B c r

lemma pairs_rational {A B : Set (Space ι)} (ha : Region A) (hb : Region B)
    {c : Space ι} (hc : ∀ i, RatVal (c i)) {r : ℝ} (hr : RatVal r) :
    Region (pullPairs A B c r) := by
  let L : Space (ι ⊕ ι) → Space ι := fun z i => z (.inl i)
  let R : Space (ι ⊕ ι) → Space ι := fun z i => z (.inr i)
  have hl : ∀ i, Aff (fun z => L z i) := fun i => Aff.proj (ι:=ι ⊕ ι) (Sum.inl i)
  have hu : ∀ i, Aff (fun z => R z i) := fun i => Aff.proj (ι:=ι ⊕ ι) (Sum.inr i)
  let S := fun i => {z | 0 ≤ R z i - (L z i + c i - r)}
  let T := fun i => {z | 0 ≤ L z i + c i + r - R z i}
  have eq : pullPairs A B c r = ((L ⁻¹' A) ∩ (R ⁻¹' B)) ∩ ((⋂ i, S i) ∩ (⋂ i, T i)) := by
    ext z
    change (L z ∈ A ∧ R z ∈ B) ∧ ((∀ i, L z i + c i - r ≤ R z i) ∧
      (∀ i, R z i ≤ L z i + c i + r)) ↔ _
    simp [S,T,sub_nonneg]
  rw [eq]
  refine ((ha.preimage L hl).inter (hb.preimage R hu)).inter ((Region.all ?_).inter (Region.all ?_))
  · exact fun i => Region.half ((hu i).sub (((hl i).add (.const (hc i))).sub (.const hr)))
  · exact fun i => Region.half ((((hl i).add (.const (hc i))).add (.const hr)).sub (hu i))

theorem transfer_rational {A B : Set (Space ι)} (ha : Region A) (hb : Region B)
    (hA : IsCompact A) (hB : IsCompact B) {c : Space ι} (hc : ∀ i, RatVal (c i))
    {r : ℝ} (hr : RatVal r) : RatVal (transfer A B c r) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  have he : MeasurePreserving e volume (productVolume ι) :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℝ)).symm
  have ho : Continuous e.symm := by
    apply continuous_pi
    rintro (i|i)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  have hk := pairs_compact hA hB c r
  have h := volume_rational (pairs_rational ha hb hc hr) (compact_pull e ho hk)
  change RatVal (volume (e ⁻¹' pairs A B c r)).toReal at h
  rw [he.measure_preimage hk.measurableSet.nullMeasurableSet] at h
  exact h

end Exact
end
end BasisSampling.Geometry

-- RationalTiles
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

lemma Aff.sum (s : Finset κ) (f : κ → Form ι) (h : ∀ i ∈ s, Aff (f i)) :
    Aff (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma row [Fintype ι] (M : Matrix ι ι ℝ) (hm : ∀ i j, RatVal (M i j)) (i : ι) :
    Aff (fun x => M.mulVec x i) :=
  Aff.sum Finset.univ (fun j x => M i j * x j) fun j _ => .mul (hm i j) (.proj j)

end Exact
end
end BasisSampling.Geometry

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry Geometry.Exact

lemma slack_rat (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    RatVal (slack I p S) :=
  (RatVal.nat _).sub (RatVal.sum S _ (fun i _ => ⟨p i,rfl⟩))

lemma trans_rat (σ τ : Admissible I p r) (i j : Axis I p r) :
    RatVal (transform σ τ i j) := by
  rw [←int_map]
  change RatVal ((intTransform σ τ i j : ℤ) : ℝ)
  exact ⟨(intTransform σ τ i j:ℤ),by simp⟩

lemma frame_rat (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    RatVal (frame τ c i j) := by
  change RatVal (cellMap (c j).1 τ i (c j).2)
  rw [cellMap,Matrix.mul_diagonal,length]
  exact (trans_rat _ _ _ _).mul (slack_rat _ _ _).inv

lemma rational_cell (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r) :
    Region (cell σ τ) := by
  let M := transform σ τ
  let H := ⋂ j, {x | 0 ≤ M.mulVec x j}
  let T := {x | 0 ≤ 1 - cost σ (M.mulVec x)}
  have he : cell σ τ = H ∩ T := by
    ext x
    simp [H,T,sub_nonneg,M,membership hm hp]
  rw [he]
  have hr := Exact.row M (trans_rat σ τ)
  refine (Region.all (fun j => Region.half (hr j))).inter (Region.half ?_)
  exact (Aff.const .one).sub (Aff.sum univ
    (fun j x => slack I p (pre σ.val j.val) * M.mulVec x j)
    fun j _ => .mul (slack_rat _ _ _) (hr j))

theorem rational_tile (hm : matroid I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (σ : Admissible I p r) :
    Region (tiles τ (frame τ c) σ) :=
  (rational_cell hm hp σ τ).preimage _ (Exact.row _ (frame_rat τ c))

lemma rational_weight (I : Subsets n → Prop) (p : Fin n → ℚ) (r σ : Order n) :
    RatVal (weight I p r σ) := by
  unfold weight
  split
  · exact RatVal.prod _ _ fun k _ => (slack_rat _ _ _).inv
  · exact .zero

lemma rational_stationary (σ : Admissible I p r) : RatVal (stationary I p r σ) :=
  (rational_weight _ _ _ _).div (RatVal.sum _ _ fun _ _ => rational_weight _ _ _ _)

lemma rational_size (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0) :
    RatVal (vol (rounded τ (frame τ c))) := by
  have ht := tiling hm hp hr τ hn
  rw [ht.cover,ht.toTiles.vol_union]
  exact RatVal.sum _ _ fun σ _ => volume_rational (rational_tile hm hp τ c σ) (ht.compact _)

end Polar
end
end BasisSampling.Program

-- RationalWalk
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

lemma RatVal.ratio {x : ℝ} (h : RatVal x) (hx : 0 ≤ x) :
    ∃ a b : ℕ, 0 < b ∧ (a:ℝ) = b*x := by
  obtain ⟨q,rfl⟩ := h
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hx
  have hp : (0:ℝ) ≤ q.num := by
    have := (le_div_iff₀ hd).mp hx
    simpa using this
  have hn : 0 ≤ q.num := by exact_mod_cast hp
  refine ⟨q.num.toNat,q.den,q.den_pos,?_⟩
  have ht : (q.num.toNat:ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [ht,Rat.cast_def,mul_div_cancel₀ _ hd.ne']

lemma common [Fintype ι] (f : ι → ℝ) (hr : ∀ i, RatVal (f i)) (hp : ∀ i, 0 ≤ f i) :
    ∃ (B : ℕ) (w : ι → ℕ), 0 < B ∧ ∀ i, (w i:ℝ) = B*f i := by
  choose a b hb he using fun i => (hr i).ratio (hp i)
  let B := ∏ i, b i
  have hd (i : ι) : b i ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  choose c hc using hd
  refine ⟨B,fun i => a i*c i,Finset.prod_pos (fun i _ => hb i),?_⟩
  intro i
  rw [hc i,Nat.cast_mul,Nat.cast_mul,he i]
  ring

end Exact
end
end BasisSampling.Geometry

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry Geometry.Exact

lemma radius_rat (m : ℕ) : RatVal (radius m) :=
  RatVal.one.div ((show RatVal 8 from ⟨8,by norm_num⟩).mul ((RatVal.nat m).pow 2))

lemma center_rat (m : ℕ) (i : Axis I p r) : RatVal (center (Axis I p r) m i) :=
  (show RatVal 2 from ⟨2,by norm_num⟩).mul (radius_rat m)

lemma rational_kernel (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (i j : Admissible I p r) : RatVal (kernel τ c i j) := by
  let K := tiles τ (frame τ c)
  let H := rounded τ (frame τ c)
  let M := joint K (center _ (N p)) (radius (N p))
  let L := 2 * vol H * cubeVol (Axis I p r) (radius (N p))
  have ht := tiling hm hp hr τ hn
  have h (x y : Admissible I p r) :
      RatVal (transfer (K x) (K y) (center _ (N p)) (radius (N p))) :=
    transfer_rational (rational_tile hm hp τ c x) (rational_tile hm hp τ c y)
      (ht.compact x) (ht.compact y) (center_rat (N p)) (radius_rat _)
  have hM (x y) : RatVal (M x y) := (h x y).add (h y x)
  have h₂ : RatVal 2 := ⟨2,by norm_num⟩
  have hL : RatVal L := (h₂.mul (rational_size hm hp hr τ c hn)).mul
    ((h₂.mul (radius_rat (N p))).pow _)
  change RatVal (completed (stationary I p r) M L i j)
  unfold completed
  apply RatVal.add ((hM i j).div hL)
  split
  · exact (rational_stationary i).sub ((RatVal.sum _ _ (fun k _ => hM i k)).div hL)
  · exact .zero

theorem concrete_chain (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) :
    ∃ z : BitsDraw.Chain I p r, z.W = kernel τ c ∧ z.φ = (inverseGap p:ℝ)⁻¹ := by
  let α := Admissible I p r
  let f (z : α × α) := kernel τ c z.1 z.2 / stationary I p r z.1
  have hw := flow hm hp hr τ c hn hs
  have h (z : α × α) : RatVal (f z) :=
    (rational_kernel hm hp hr τ c hn _ _).div (rational_stationary _)
  obtain ⟨B,w,hB,he⟩ := common f h fun z => div_nonneg (hw.nn _ _) (hw.pos _).le
  exact ⟨⟨_,_,hw,le_rfl,B,hB,fun i j => w (i,j),fun i j => he (i,j)⟩,rfl,rfl⟩

theorem chain_exists (hm : matroid I) (hp : Promised I p) :
    let r := chainOrder I p
    let τ := BitsDraw.ref I p r
    ∃ (c : Choice I p r) (z : BitsDraw.Chain I p r),
      (frame τ c).det ≠ 0 ∧ Stable τ (frame τ c) ∧ z.W = kernel τ c ∧
        z.φ = (inverseGap p:ℝ)⁻¹ := by
  intro r τ
  have hr : MaxChain I p r := maximal_order hm hp
  obtain ⟨_,c,_,_,hn,hs,_⟩ := conditioning hm hp hr τ
  obtain ⟨z,hz⟩ := concrete_chain hm hp hr τ c hn hs
  exact ⟨c,z,hn,hs,hz⟩

end Polar
end
end BasisSampling.Program

-- CanonicalCounts
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

def RatVal.fraction {x : ℝ} (h : RatVal x) : ℚ := Classical.choose h
lemma RatVal.fraction_spec {x : ℝ} (h : RatVal x) : (h.fraction : ℝ) = x :=
  Classical.choose_spec h
lemma RatVal.fraction_unique {x : ℝ} (h : RatVal x) {q : ℚ} (hq : (q:ℝ) = x) : h.fraction = q := by
  exact_mod_cast h.fraction_spec.trans hq.symm

def denominator [Fintype ι] (f : ι → ℚ) := ∏ i, (f i).den
def numerator [Fintype ι] (f : ι → ℚ) (i : ι) :=
  (f i).num.toNat * (denominator f / (f i).den)

lemma denominator_pos [Fintype ι] (f : ι → ℚ) : 0 < denominator f :=
  Finset.prod_pos fun i _ => (f i).den_pos

theorem clear_entry [Fintype ι] (f : ι → ℚ) (i : ι) (h : (0:ℝ) ≤ f i) :
    (numerator f i : ℝ) = denominator f * (f i:ℝ) := by
  have hd : (f i).den ∣ denominator f := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have he : (((denominator f / (f i).den : ℕ) : ℝ) * (f i).den) = denominator f := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hp : (0:ℝ) < (f i).den := by exact_mod_cast (f i).den_pos
  rw [Rat.cast_def] at h
  have nn : (0:ℝ) ≤ (f i).num := by simpa using (le_div_iff₀ hp).mp h
  have hn : 0 ≤ (f i).num := by exact_mod_cast nn
  have ht : ((f i).num.toNat:ℝ) = (f i).num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [numerator,Nat.cast_mul,ht,Rat.cast_def,←he,mul_assoc,mul_div_cancel₀ _ hp.ne',mul_comm]

end Exact
end
end BasisSampling.Geometry

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry Geometry.Exact

def fractions (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (z : Admissible I p r × Admissible I p r) : ℚ :=
  ((rational_kernel hm hp hr τ c hn z.1 z.2).div (rational_stationary z.1)).fraction

lemma fraction_entry (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (i j : Admissible I p r) :
    (fractions hm hp hr τ c hn (i,j):ℝ) = kernel τ c i j / stationary I p r i :=
  RatVal.fraction_spec _

def counted (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) : BitsDraw.Chain I p r where
  W := kernel τ c
  φ := (inverseGap p:ℝ)⁻¹
  flow := flow hm hp hr τ c hn hs
  cut := le_rfl
  B := denominator (fractions hm hp hr τ c hn)
  positive := denominator_pos _
  w i j := numerator (fractions hm hp hr τ c hn) (i,j)
  counts i j := by
    have h := flow hm hp hr τ c hn hs
    have he := fraction_entry hm hp hr τ c hn i j
    rw [←he]
    exact clear_entry _ _ (he.symm ▸ div_nonneg (h.nn i j) (h.pos i).le)

end Polar
end
end BasisSampling.Program

-- MachineInterface
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open BitsDraw Rare
variable {Q R S : Type}

def Programs (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hm : matroid I) (hp : Promised I p) :=
  let r := chainOrder I p
  let τ := BitsDraw.ref I p r
  let hr := maximal_order hm hp
  ∃ (c : Choice I p r) (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let z := counted hm hp hr τ c hn hs
    let x := encode p
    let q := precise x
    Draw A (ask I) x false (z.approx q) (poly a b x.length) ∧
    Installed U P (ask I) x (z.table hm hp hr q xs hu hall) (costly a b K x.length)

theorem reduce_to_programs [Fintype Q] [Fintype R] [Fintype S]
    (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p), Programs A U P a b K I p hm hp) :
    Atlas500.GroupC.TCS2861 := by
  apply BitsDraw.reduce_to_data A U P a b K
  intro n hn I p hm hp
  obtain ⟨c,hc,hs,xs,hu,hall,hh⟩ := h n hn I p hm hp
  exact ⟨chainOrder I p,maximal_order hm hp,
    counted hm hp (maximal_order hm hp) (BitsDraw.ref I p _) c hc hs,xs,hu,hall,hh⟩

end Polar
end
end BasisSampling.Program

-- RationalRows
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

structure Row (n : ℕ) where
  bias : ℚ
  coef : Fin n → ℚ
deriving DecidableEq

namespace Row
def scalar (c : ℚ) : Row n := ⟨c,fun _ => 0⟩
def plus (u v : Row n) : Row n := ⟨u.bias + v.bias,fun i => u.coef i + v.coef i⟩
def times (q : ℚ) (u : Row n) : Row n := ⟨q*u.bias,fun i => q*u.coef i⟩
def drop (u : Row (n+1)) : Row n := ⟨u.bias,fun i => u.coef i.succ⟩
def root (u : Row (n+1)) : Row n := u.drop.times (-(u.coef 0)⁻¹)
def restrictTo (h : Row n) (u : Row (n+1)) : Row n := u.drop.plus (h.times (u.coef 0))

noncomputable def val (u : Row n) (x : Vec n) : ℝ :=
  u.bias + ∑ i, (u.coef i:ℝ) * x i

lemma affine (u : Row n) : Aff u.val := by
  refine .add (.const ⟨u.bias,rfl⟩) ?_
  apply Aff.sum
  intro i _
  exact .mul ⟨u.coef i,rfl⟩ (.proj _)

@[simp] lemma val_scalar (c : ℚ) (y : Vec n) : (scalar c).val y = (c:ℝ) := by
  simp [val,scalar]

@[simp] lemma val_plus (u v : Row n) (y : Vec n) :
    (u.plus v).val y = u.val y + v.val y := by
  simp [val,plus,add_mul,Finset.sum_add_distrib]
  ring

@[simp] lemma val_times (q : ℚ) (u : Row n) (y : Vec n) :
    (u.times q).val y = (q:ℝ)*u.val y := by
  simp [val,times,mul_add,Finset.mul_sum,mul_assoc]

lemma at_head (u : Row (n+1)) (t : ℝ) (y : Vec n) :
    u.val (put t y) = (u.coef 0:ℝ)*t + u.drop.val y := by
  simp only [val,Fin.sum_univ_succ,put_zero,put_succ,drop]
  ring

@[simp] lemma val_restrict (u : Row (n+1)) (h : Row n) (y : Vec n) :
    (restrictTo h u).val y = u.val (put (h.val y) y) := by
  rw [restrictTo,val_plus,val_times,at_head,add_comm]

lemma val_injective : Function.Injective (@val n) := by
  intro u v he
  have hb : u.bias = v.bias := by
    have h := congrFun he 0
    simpa [val] using h
  have hw : u.coef = v.coef := by
    funext j
    have h := congrFun he (fun i => if i = j then 1 else 0)
    simpa [val,mul_ite,hb] using h
  cases u
  cases v
  congr

end Row
end Compute
end BasisSampling.Geometry.Exact

-- ComputedBounds
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

abbrev RegionData (n : ℕ) := Finset (Row n)
def lower (p : RegionData (n+1)) : RegionData n :=
  insert (Row.scalar (-2)) ((p.filter fun u => 0 < u.coef 0).image Row.root)
def upper (p : RegionData (n+1)) : RegionData n :=
  insert (Row.scalar 2) ((p.filter fun u => u.coef 0 < 0).image Row.root)
def face (p : RegionData (n+1)) (h : Row n) : RegionData n :=
  p.image (Row.restrictTo h)

noncomputable section
open scoped Classical
def feasible (p : RegionData n) : Set (Vec n) := {x | ∀ u ∈ p, 0 ≤ u.val x}
def caged (p : RegionData n) := ∀ x ∈ feasible p, ∀ i, |x i| ≤ 2
def functions (s : RegionData n) := s.image Row.val

lemma face_eq (p : RegionData (n+1)) (h : Row n) :
    feasible (face p h) = onGraph (feasible p) h.val := by
  ext y
  simp [feasible,face,onGraph]

lemma face_caged {p : RegionData (n+1)} (hc : caged p) (h : Row n) :
    caged (face p h) := by
  intro x hx i
  rw [face_eq] at hx
  simpa only [put_succ] using hc (put (h.val x) x) hx i.succ

lemma lower_iff (p : RegionData (n+1)) (y : Vec n) (t : ℝ) :
    (∀ f ∈ functions (lower p), f y ≤ t) ↔
      -2 ≤ t ∧ ∀ u ∈ p, 0 < u.coef 0 → u.root.val y ≤ t := by
  simp [functions,lower]
  intro _
  constructor
  · exact fun h u hu ha => h _ u hu ha rfl
  · rintro h _ u hu ha rfl
    exact h u hu ha

lemma upper_iff (p : RegionData (n+1)) (y : Vec n) (t : ℝ) :
    (∀ f ∈ functions (upper p), t ≤ f y) ↔
      t ≤ 2 ∧ ∀ u ∈ p, u.coef 0 < 0 → t ≤ u.root.val y := by
  simp [functions,upper]
  intro _
  constructor
  · exact fun h u hu ha => h _ u hu ha rfl
  · rintro h _ u hu ha rfl
    exact h u hu ha

lemma hasRoot (u : Row (n+1)) (y : Vec n) (hn : u.coef 0 ≠ 0) :
    (u.coef 0:ℝ) * u.root.val y = - u.drop.val y := by
  have ha : (u.coef 0:ℝ) ≠ 0 := by exact_mod_cast hn
  simp [Row.root,ha]

lemma test_above (u : Row (n+1)) (y : Vec n) (t : ℝ) (ha : 0 < u.coef 0) :
    0 ≤ u.val (put t y) ↔ u.root.val y ≤ t := by
  have he : 0 < (u.coef 0:ℝ) := by exact_mod_cast ha
  rw [Row.at_head]
  constructor
  · intro H
    by_contra! h
    linarith [hasRoot u y ha.ne',mul_lt_mul_of_pos_left h he]
  · intro h
    linarith [hasRoot u y ha.ne',mul_le_mul_of_nonneg_left h he.le]

lemma test_below (u : Row (n+1)) (y : Vec n) (t : ℝ) (ha : u.coef 0 < 0) :
    0 ≤ u.val (put t y) ↔ t ≤ u.root.val y := by
  have he : (u.coef 0:ℝ) < 0 := by exact_mod_cast ha
  rw [Row.at_head]
  constructor
  · intro H
    by_contra! h
    linarith [hasRoot u y ha.ne,mul_lt_mul_of_neg_left h he]
  · intro h
    linarith [hasRoot u y ha.ne,mul_le_mul_of_nonpos_left h he.le]

lemma all_aff (s : RegionData n) : ∀ f ∈ functions s, Aff f := by
  intro f hf
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hf
  exact u.affine

theorem computed_endpoints (p : RegionData (n+1)) (hc : caged p) :
    Endpoints (feasible p) (functions (lower p)) (functions (upper p)) := by
  refine ⟨(Finset.insert_nonempty _ _).image _,(Finset.insert_nonempty _ _).image _,
    all_aff _,all_aff _,?_⟩
  rintro y ⟨s,hs⟩ t
  change put s y ∈ feasible p at hs
  rw [Bounds,lower_iff,upper_iff]
  constructor
  · intro ht
    have hu := hc (put t y) ht 0
    rw [put_zero,abs_le] at hu
    exact ⟨⟨hu.1,fun u h a => (test_above u y t a).mp (ht u h)⟩,
      ⟨hu.2,fun u h a => (test_below u y t a).mp (ht u h)⟩⟩
  · rintro ⟨⟨_,hl⟩,_,hr⟩ u hu
    rcases lt_trichotomy (u.coef 0) 0 with h|h|h
    · exact (test_below u y t h).mpr (hr u hu h)
    · simpa [Row.at_head,h] using hs u hu
    · exact (test_above u y t h).mpr (hl u hu h)

end
end Compute
end BasisSampling.Geometry.Exact

-- ProductSplit
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

abbrev Factors (n : ℕ) := List (Row n)
abbrev Leaf (n : ℕ) := ℕ → Factors n → ℚ

def expand (F : Leaf n) : Factors (n+1) → Leaf n
  | [], k, a => F k a
  | u::us, k, a =>
      u.coef 0 * expand F us (k+1) a + expand F us k (u.drop :: a)

noncomputable section
def product (a : Factors n) (x : Vec n) := (a.map fun u => u.val x).prod

@[simp] lemma product_nil (x : Vec n) : product [] x = 1 := rfl
@[simp] lemma product_cons (u : Row n) (a : Factors n) (x : Vec n) :
    product (u::a) x = u.val x * product a x := rfl

lemma product_poly (a : Factors n) : Poly (product a) := by
  induction a with
  | nil => exact .aff (.const .one)
  | cons u us ih => exact (.mul (.aff u.affine) ih)

lemma product_repeat (u : Row n) (k : ℕ) (a : Factors n) (x : Vec n) :
    product (List.replicate k u ++ a) x = u.val x ^ k * product a x := by
  simp [product]

def term (a : Factors (n+1)) (k : ℕ) (b : Factors n) (x : Vec (n+1)) :=
  product a x * powerTerm k (product b) x

lemma term_cont (a : Factors (n+1)) (k : ℕ) (b : Factors n) :
    Continuous (term a k b) :=
  (product_poly a).cont.mul (Expanded.term k (product_poly b)).cont

lemma term_decompose (u : Row (n+1)) (a : Factors (n+1)) (k : ℕ) (b : Factors n) :
    term (u::a) k b = fun x =>
      (u.coef 0:ℝ) * term a (k+1) b x + term a k (u.drop::b) x := by
  funext x
  have hx : put (x 0) (tail x) = x := by
    funext j
    cases j using Fin.cases with
    | zero => rw [put_zero]
    | succ i => rw [put_succ]; rfl
  have he := u.at_head (x 0) (tail x)
  rw [hx] at he
  simp only [term,powerTerm,product_cons,he,pow_succ]
  ring

lemma expand_exact {P : Set (Vec (n+1))} (hc : IsCompact P) {F : Leaf n}
    (h : ∀ k b, (F k b:ℝ) = ∫ x in P, powerTerm k (product b) x)
    (a : Factors (n+1)) (k : ℕ) (b : Factors n) :
    (expand F a k b:ℝ) = ∫ x in P, term a k b x := by
  induction a generalizing k b with
  | nil => simp [expand,h,term]
  | cons u a ih =>
    rw [expand, Rat.cast_add,Rat.cast_mul,term_decompose,integral_add
      (((term_cont a (k+1) b).const_mul _).continuousOn.integrableOn_compact hc)
      ((term_cont a k (u.drop::b)).continuousOn.integrableOn_compact hc),
      integral_const_mul,ih,ih]

end
end Compute
end BasisSampling.Geometry.Exact

-- ComputeStep
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

abbrev Routine (n : ℕ) := RegionData n → Factors n → ℚ
def atHeight (f : Routine n) (p : RegionData (n+1)) (k : ℕ) (b : Factors n) (u : Row n) :=
  f (face p u) (List.replicate (k+1) u ++ b) / ((k:ℚ)+1)

def heights (f : Routine n) (p : RegionData (n+1)) : Leaf n := fun k b =>
  (∑ u ∈ upper p, atHeight f p k b u) - ∑ u ∈ lower p, atHeight f p k b u

def compute : (n : ℕ) → Routine n
  | 0, p, a => if ∀ u ∈ p, 0 ≤ u.bias then (a.map Row.bias).prod else 0
  | n+1, p, a => expand (heights (compute n) p) a 0 []

noncomputable section
open scoped Classical
def Correct (f : Routine n) :=
  ∀ p : RegionData n, caged p → IsCompact (feasible p) →
    ∀ a : Factors n, (f p a:ℝ) = ∫ x in feasible p, product a x

variable {f : Routine n} {p : RegionData (n+1)}

lemma height_exact (hf : Correct f) (hp : caged p) (hc : IsCompact (feasible p))
    (k : ℕ) (b : Factors n) (u : Row n) :
    (atHeight f p k b u:ℝ) = ∫ y, boundaryTerm (feasible p) k (product b) u.val y := by
  have hh : IsCompact (feasible (face p u)) := by
    rw [face_eq]
    exact graph_compact hc u.affine
  rw [atHeight,Rat.cast_div,hf _ (face_caged hp u) hh,face_eq,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_one,←integral_div]
  unfold boundaryTerm
  rw [integral_indicator (graph_compact hc u.affine).measurableSet]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [product_repeat]
  ring

lemma heights_sum (hf : Correct f) (hp : caged p) (hc : IsCompact (feasible p))
    (k : ℕ) (b : Factors n) (s : RegionData n) :
    ((∑ u ∈ s, atHeight f p k b u : ℚ):ℝ) =
      ∫ y, ∑ g ∈ functions s, boundaryTerm (feasible p) k (product b) g y := by
  rw [Rat.cast_sum,integral_finsetSum (functions s) fun g hg =>
    boundary_integrable hc (product_poly b) (all_aff s g hg) k,functions,
    Finset.sum_image Row.val_injective.injOn]
  exact Finset.sum_congr rfl fun u _ => height_exact hf hp hc k b u

theorem heights_exact (hf : Correct f) (hp : caged p) (hc : IsCompact (feasible p))
    (k : ℕ) (b : Factors n) :
    (heights f p k b:ℝ) = ∫ x in feasible p, powerTerm k (product b) x := by
  have e := computed_endpoints p hp
  have he (t : ℝ) (y : Vec n) : powerTerm k (product b) (put t y) = t^k * product b y := by
    have h : tail (put t y) = y := funext (fun i => put_succ _ _ _)
    rw [powerTerm,h,put_zero]
  rw [heights,Rat.cast_sub,heights_sum hf hp hc,heights_sum hf hp hc,
    ←integral_sub
      (integrable_finsetSum _ fun g hg => boundary_integrable hc (product_poly b) (e.affR g hg) k)
      (integrable_finsetSum _ fun g hg => boundary_integrable hc (product_poly b) (e.affL g hg) k),
    fubini_head hc (Expanded.term k (product_poly b)).cont]
  simp_rw [he]
  apply integral_congr_ae
  filter_upwards [ae_distinct _ e.affL,ae_distinct _ e.affR] with y hL hR
  exact (fiber_moment e k (product b) hL hR).symm

end
end Compute
end BasisSampling.Geometry.Exact

-- ComputeVolume
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

def volumeOf (p : RegionData n) : ℚ := compute n p []

noncomputable section
open scoped Classical

lemma point_value (a : Factors 0) (x : Vec 0) :
    product a x = ((a.map Row.bias).prod:ℚ) := by
  induction a with
  | nil => simp
  | cons u us ih => simp [Row.val,ih]

lemma correct_zero : Correct (compute 0) := by
  intro p _ _ a
  have he (x : Vec 0) : x ∈ feasible p ↔ ∀ u ∈ p, 0 ≤ u.bias := by
    simp [feasible,Row.val]
  rw [compute]
  split
  next h =>
    have hP : feasible p = Set.univ := Set.eq_univ_of_forall (fun x => (he x).mpr h)
    have hv : (volume : Measure (Vec 0)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = _
      simp
    rw [hP,setIntegral_univ]
    simp_rw [point_value]
    rw [integral_const,measureReal_def,hv,ENNReal.toReal_one,one_smul]
  next h =>
    have hP : feasible p = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ((he x).mp hx)
    simp [hP]

theorem correct (n : ℕ) : Correct (compute n) := by
  induction n with
  | zero => exact correct_zero
  | succ n ih =>
    intro p hp hc a
    rw [compute,expand_exact hc (heights_exact ih hp hc)]
    simp [term,powerTerm]

lemma compact_feasible (p : RegionData n) (hp : caged p) : IsCompact (feasible p) := by
  have hclosed : IsClosed (feasible p) := by
    have h : feasible p = ⋂ u ∈ p, {x | 0 ≤ u.val x} := by ext x; simp [feasible]
    rw [h]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const u.affine.cont
  refine (isCompact_Icc (a := (fun _ : Fin n => (-2:ℝ))) (b := fun _ => (2:ℝ))).of_isClosed_subset
    hclosed ?_
  exact fun x hx => ⟨fun i => (abs_le.mp (hp x hx i)).1,fun i => (abs_le.mp (hp x hx i)).2⟩

theorem volumeOf_eq (p : RegionData n) (hp : caged p) :
    (volumeOf p:ℝ) = vol (feasible p) := by
  rw [volumeOf,correct n _ hp (compact_feasible p hp)]
  simp [vol]

end
end Compute
end BasisSampling.Geometry.Exact

-- ScalarBits
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

structure Fits (b : ℕ) (x : ℚ) : Prop where
  num : x.num.natAbs ≤ 2^b
  den : x.den ≤ 2^b

namespace Fits

variable {a b : ℕ} {x y : ℚ}
lemma mono (h : Fits a x) (hab : a ≤ b) : Fits b x :=
  ⟨h.num.trans (Nat.pow_le_pow_right (by decide) hab),
   h.den.trans (Nat.pow_le_pow_right (by decide) hab)⟩

lemma zero (b : ℕ) : Fits b 0 := by
  constructor <;> simp [Nat.one_le_two_pow]
lemma one (b : ℕ) : Fits b 1 := by
  constructor <;> simp [Nat.one_le_two_pow]
lemma two : Fits 1 2 := by constructor <;> decide +kernel
lemma nat (k : ℕ) : Fits k k := by
  constructor
  · simpa using (@Nat.lt_two_pow_self k).le
  · simpa using (@Nat.one_le_two_pow k)
lemma neg (h : Fits a x) : Fits a (-x) := by
  constructor
  · simpa using h.num
  · simpa using h.den

lemma inv (h : Fits a x) : Fits a x⁻¹ := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_sign]
    split <;> simp [h.den]
  · rw [Rat.den_inv]
    split
    · exact Nat.one_le_two_pow
    · exact h.num

lemma mul (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x*y) := by
  constructor
  · rw [Rat.num_mul,pow_add]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx.num hy.num
  · rw [Rat.den_mul,pow_add]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hx.den hy.den)

lemma div (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma add (hx : Fits a x) (hy : Fits b y) : Fits (a+b+1) (x+y) := by
  constructor
  · rw [Rat.num_add,pow_succ,pow_add,Nat.mul_two]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul hx.num hy.den)
      ((Nat.mul_le_mul hy.num hx.den).trans_eq (Nat.mul_comm _ _))
  · rw [Rat.den_add,pow_succ,pow_add,Nat.mul_two]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hx.den hy.den).trans (Nat.le_add_right _ _))

lemma sub (hx : Fits a x) (hy : Fits b y) : Fits (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Fits b (f i)) :
    Fits (s.card * (b+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).mono (by rw [Nat.add_mul,one_mul]; omega)
end Fits

end Compute
end BasisSampling.Geometry.Exact

-- RowBits
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

def Row.Bounded (b : ℕ) (u : Row n) := Fits b u.bias ∧ ∀ i, Fits b (u.coef i)
def RowsAt (b : ℕ) (p : RegionData n) := ∀ u ∈ p, u.Bounded b
def FactorsAt (b : ℕ) (a : Factors n) := ∀ u ∈ a, u.Bounded b

variable {b c : ℕ}

namespace Row.Bounded
lemma mono {u : Row n} (hu : u.Bounded b) (h : b ≤ c) : u.Bounded c :=
  ⟨hu.1.mono h,fun i => (hu.2 i).mono h⟩
lemma scalar {x : ℚ} (h : Fits b x) : (Row.scalar (n:=n) x).Bounded b :=
  ⟨h,fun _ => Fits.zero b⟩
lemma plus {u v : Row n} (hu : u.Bounded b) (hv : v.Bounded c) :
    (u.plus v).Bounded (b+c+1) := ⟨hu.1.add hv.1,fun i => (hu.2 i).add (hv.2 i)⟩
lemma times {u : Row n} (hu : u.Bounded b) {q : ℚ} (hq : Fits c q) :
    (u.times q).Bounded (c+b) := ⟨hq.mul hu.1,fun i => hq.mul (hu.2 i)⟩
lemma drop {u : Row (n+1)} (hu : u.Bounded b) : u.drop.Bounded b :=
  ⟨hu.1,fun i => hu.2 i.succ⟩
lemma root {u : Row (n+1)} (hu : u.Bounded b) : u.root.Bounded (2*b+1) :=
  (hu.drop.times (hu.2 0).inv.neg).mono (by omega)
lemma restrictTo {u : Row (n+1)} (hu : u.Bounded b) {h : Row n} (hh : h.Bounded (2*b+1)) :
    (Row.restrictTo h u).Bounded (4*b+2) :=
  (hu.drop.plus (hh.times (hu.2 0))).mono (by omega)
end Row.Bounded

variable {p : RegionData (n+1)}

lemma RowsAt.lower (hp : RowsAt b p) : RowsAt (2*b+1) (lower p) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact .scalar (Fits.two.neg.mono (by omega))
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (hp v (Finset.mem_filter.mp hv).1).root

lemma RowsAt.upper (hp : RowsAt b p) : RowsAt (2*b+1) (upper p) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact .scalar (Fits.two.mono (by omega))
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (hp v (Finset.mem_filter.mp hv).1).root

lemma RowsAt.face (hp : RowsAt b p) {h : Row n} (hh : h.Bounded (2*b+1)) :
    RowsAt (4*b+2) (face p h) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (hp v hv).restrictTo hh

lemma FactorsAt.next {a : Factors n} (ha : FactorsAt b a) {h : Row n}
    (hh : h.Bounded (2*b+1)) (k : ℕ) : FactorsAt (4*b+2) (List.replicate k h ++ a) := by
  intro u hu
  rcases List.mem_append.mp hu with hl|hr
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    exact hh.mono (by omega)
  · exact (ha u hr).mono (by omega)

lemma upper_count (p : RegionData (n+1)) : (upper p).card ≤ p.card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)
lemma lower_count (p : RegionData (n+1)) : (lower p).card ≤ p.card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)

end Compute
end BasisSampling.Geometry.Exact

-- SplitBits
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

lemma constant_bits {a : Factors n} {b : ℕ} (h : FactorsAt b a) :
    Fits (a.length*b) (a.map Row.bias).prod := by
  induction a with
  | nil => exact Fits.one _
  | cons u us ih =>
    have hu := h u (by simp)
    have hv := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    exact (hu.1.mul hv).mono (by rw [Nat.add_mul,one_mul]; omega)

lemma split_bits {F : Leaf n} {a : Factors (n+1)} {b c N : ℕ}
    (hf : ∀ k (z : Factors n), k + z.length ≤ N → FactorsAt b z → Fits c (F k z))
    (ha : FactorsAt b a) (k : ℕ) (z : Factors n)
    (ht : a.length+k+z.length ≤ N) (hz : FactorsAt b z) :
    Fits (2^a.length * (c+b+1) - (b+1)) (expand F a k z) := by
  induction a generalizing k z with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,expand]
    exact (hf k z (by simpa using ht) hz).mono (by omega)
  | cons u us ih =>
    have hu := ha u (by simp)
    have hus : FactorsAt b us := fun v hv => ha v (List.mem_cons_of_mem u hv)
    have hz' : FactorsAt b (u.drop::z) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact hu.drop
      · exact hz v h
    rw [List.length_cons] at ht
    have h₁ := ih hus (k+1) z (by omega) hz
    have h₂ := ih hus k (u.drop::z) (by rw [List.length_cons]; omega) hz'
    rw [expand,List.length_cons]
    apply (((hu.2 0).mul h₁).add h₂).mono
    have hh : b+1 ≤ 2^us.length * (c+b+1) :=
      (show b+1 ≤ c+b+1 by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    rw [pow_succ,Nat.mul_right_comm (2^us.length),Nat.mul_two]
    omega

end Compute
end BasisSampling.Geometry.Exact

-- ComputeBits
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

def boundaryBudget (M N c : ℕ) := (M+1)*(c+(N+1)+1)
def bitBudget (M N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => N*b
  | n+1,b =>
    let t := boundaryBudget M N (bitBudget M N n (4*b+2))
    2^N * (t + t + 1 + b + 1)

def SizeBound (M N n : ℕ) :=
  ∀ (b : ℕ) (p : RegionData n) (a : Factors n), p.card ≤ M → n+a.length ≤ N →
    RowsAt b p → FactorsAt b a → Fits (bitBudget M N n b) (compute n p a)

variable {M N b : ℕ} {p : RegionData (n+1)}

lemma height_bits (ih : SizeBound M N n) (hm : p.card ≤ M) (hp : RowsAt b p)
    (k : ℕ) (z : Factors n) (hk : k+z.length ≤ N-(n+1)) (hn : n+1 ≤ N)
    (hz : FactorsAt b z) (s : RegionData n) (hs : s.card ≤ p.card+1)
    (hu : RowsAt (2*b+1) s) :
    Fits (boundaryBudget M N (bitBudget M N n (4*b+2)))
      (∑ u ∈ s, atHeight (compute n) p k z u) := by
  let c := bitBudget M N n (4*b+2)
  have he (u) (h : u ∈ s) : Fits (c+(N+1)) (atHeight (compute n) p k z u) := by
    have hh := hu u h
    have ht := ih (4*b+2) (face p u) (List.replicate (k+1) u ++ z)
      (Finset.card_image_le.trans hm) (by rw [List.length_append,List.length_replicate]; omega)
      (hp.face hh) (hz.next hh _)
    have hq : Fits (N+1) ((k:ℚ)+1) := by
      have hh := Fits.nat (k+1)
      rw [Nat.cast_add,Nat.cast_one] at hh
      exact hh.mono (by omega)
    exact ht.div hq
  exact (Fits.sum _ _ he).mono (Nat.mul_le_mul_right _ (by omega))

theorem compute_bits (M N n : ℕ) : SizeBound M N n := by
  induction n with
  | zero =>
    intro b p a _ ha _ hz
    rw [bitBudget,compute]
    split
    · exact (constant_bits hz).mono (Nat.mul_le_mul_right _ (by omega))
    · exact Fits.zero _
  | succ n ih =>
    intro b p a hm ha hp hz
    let t := boundaryBudget M N (bitBudget M N n (4*b+2))
    have hh (k : ℕ) (z : Factors n) (hk : k+z.length ≤ N-(n+1)) (hw : FactorsAt b z) :
        Fits (t+t+1) (heights (compute n) p k z) :=
      (height_bits ih hm hp k z hk (by omega) hw _ (upper_count p) hp.upper).sub
        (height_bits ih hm hp k z hk (by omega) hw _ (lower_count p) hp.lower)
    rw [compute,bitBudget]
    have he := split_bits hh hz 0 [] (by simp; omega) (by simp [FactorsAt])
    exact he.mono ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))))

end Compute
end BasisSampling.Geometry.Exact

-- VolumeBits
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

lemma one_step_budget (M N b y : ℕ) :
    2^N * (boundaryBudget M N y + boundaryBudget M N y + 1 + b + 1) + (b+1) + (N+1) ≤
    2^N * (4*2^M) * (y+(4*b+2+1)+(N+1)) := by
  let L := y+(4*b+2+1)+(N+1)
  have hM : M+1 ≤ 2^M := Nat.lt_two_pow_self
  have ht : boundaryBudget M N y ≤ 2^M*L :=
    Nat.mul_le_mul hM (by unfold L; omega)
  have hb : b+2 ≤ 2^M*L :=
    (show b+2 ≤ L by unfold L; omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hd : b+1+(N+1) ≤ 2^N*(2^M*L) :=
    ((show b+1+(N+1) ≤ L by unfold L; omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  calc
    _ ≤ 2^N * (3*(2^M*L)) + 2^N*(2^M*L) := by
      rw [Nat.add_assoc _ (b+1) (N+1)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hd
    _ = _ := by unfold L; ring

theorem budget_bound (M N n b : ℕ) :
    bitBudget M N n b + (b+1) + (N+1) ≤ 2^((N+M+4)*(n+1)) * (b+1) := by
  induction n generalizing b with
  | zero =>
    have h : N+1 ≤ 2^N := Nat.lt_two_pow_self
    have e : 2^N * 2 ≤ 2^((N+M+4)*(0+1)) := by
      rw [←pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [bitBudget]
    exact (show N*b+(b+1)+(N+1) ≤ (N+1)*2*(b+1) by nlinarith).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 2 h).trans e))
  | succ n ih =>
    rw [bitBudget]
    refine (one_step_budget _ _ _ _).trans ?_
    have he := (ih (4*b+2)).trans (Nat.mul_le_mul_left _ (show 4*b+2+1 ≤ 4*(b+1) by omega))
    refine (Nat.mul_le_mul_left _ he).trans_eq ?_
    rw [Nat.mul_succ (N+M+4) (n+1),pow_add,pow_add _ (N+M) 4,pow_add _ N M]
    ring

theorem volume_bits {m b : ℕ} (p : RegionData n) (hm : p.card ≤ m) (hp : RowsAt b p) :
    Fits (2^((n+m+4)*(n+1)) * (b+1)) (volumeOf p) := by
  have h := compute_bits m n n b p [] hm (by simp) hp (by simp [FactorsAt])
  exact h.mono ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (budget_bound m n n b)))

end Compute
end BasisSampling.Geometry.Exact

-- InputRows
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

namespace Row
variable {ι : Type}
def project (i : Fin n) : Row n := ⟨0,fun j => if i = j then 1 else 0⟩
def minus (u v : Row n) := u.plus (v.times (-1))
def linear (s : Finset ι) (q : ι → ℚ) (u : ι → Row n) : Row n :=
  ⟨∑ i ∈ s, q i * (u i).bias,fun j => ∑ i ∈ s, q i * (u i).coef j⟩

@[simp] lemma val_project (i : Fin n) (x : Vec n) : (project i).val x = x i := by
  simp [val,project,apply_ite Rat.cast,ite_mul]

@[simp] lemma val_minus (u v : Row n) (x : Vec n) :
    (u.minus v).val x = u.val x - v.val x := by simp [minus,sub_eq_add_neg]

lemma val_linear (s : Finset ι) (q : ι → ℚ) (u : ι → Row n) (x : Vec n) :
    (linear s q u).val x = ∑ i ∈ s, (q i:ℝ) * (u i).val x := by
  simp only [val, linear,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ)]

lemma project_bits (i : Fin n) : (project i).Bounded 0 := by
  refine ⟨Fits.zero _,fun j => ?_⟩
  simp only [project]
  split
  · exact Fits.one _
  · exact Fits.zero _

lemma Bounded.minus {a b : ℕ} {u v : Row n} (hu : u.Bounded a) (hv : v.Bounded b) :
    (u.minus v).Bounded (a+b+1) :=
  (hu.plus (hv.times (Fits.one 0).neg)).mono (by omega)

lemma linear_bits {a b : ℕ} (s : Finset ι) (q : ι → ℚ) (u : ι → Row n)
    (hq : ∀ i ∈ s, Fits a (q i)) (hu : ∀ i ∈ s, (u i).Bounded b) :
    (linear s q u).Bounded (s.card * (a+b+1)) :=
  ⟨Fits.sum _ _ fun i hi => (hq i hi).mul (hu i hi).1,
    fun j => Fits.sum _ _ fun i hi => (hq i hi).mul ((hu i hi).2 j)⟩

end Row
end Compute
end BasisSampling.Geometry.Exact

-- FrameInputs
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def slackQ (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) : ℚ :=
  (rk I S:ℚ) - ∑ i ∈ S, p i
def changeQ (σ τ : Admissible I p r) (i j : Axis I p r) : ℚ :=
  intTransform σ τ i j
def frameQ (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) : ℚ :=
  changeQ τ (c j).1 i (c j).2 * (slackQ I p (pre (c j).1.val (c j).2.val))⁻¹

@[simp] lemma slackQ_eq (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    (slackQ I p S:ℝ) = slack I p S := by simp [slackQ,slack]
@[simp] lemma changeQ_eq (σ τ : Admissible I p r) (i j : Axis I p r) :
    (changeQ σ τ i j:ℝ) = transform σ τ i j := by
  rw [←int_map,changeQ,Rat.cast_intCast]
  rfl
@[simp] lemma frameQ_eq (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    (frameQ τ c i j:ℝ) = frame τ c i j := by
  change _ = cellMap (c j).1 τ i (c j).2
  rw [cellMap,Matrix.mul_diagonal,length,frameQ,Rat.cast_mul,Rat.cast_inv,slackQ_eq,changeQ_eq]

def rowBudget (m : ℕ) := m + m*(m+1) + 1

lemma input_bits (p : Fin n → ℚ) (i : Fin n) : Fits (N p) (p i) := by
  have hh : (ratBits (p i)).length ≤ N p := by
    have hu := Finset.single_le_sum (f:=fun i => (ratBits (p i)).length)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [N,encode,List.length_append,List.length_flatten,List.map_ofFn,List.sum_ofFn,
        Function.comp_def]
    omega
  have h : (p i).num.natAbs.log2+1 ≤ (ratBits (p i)).length := by
    simp [ratBits,intBits,codeNat,pack,bin]
    omega
  refine ⟨Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (h.trans hh)),?_⟩
  exact ((Nat.le_of_dvd (denom_pos p) (one_denom p i)).trans (denom_le p)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold N; omega))

lemma slackQ_bits (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    Fits (rowBudget (N p)) (slackQ I p S) := by
  have h : rk I S ≤ n := by
    unfold rk
    apply Finset.sup_le
    intro A _
    exact (card_le_univ A).trans_eq (Fintype.card_fin n)
  have hc := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have hh := Fits.sum S p (fun i _ => input_bits p i)
  exact ((Fits.nat _).sub hh).mono (Nat.add_le_add_right
    (Nat.add_le_add (h.trans ((Nat.le_succ n).trans (n_le_N p))) (Nat.mul_le_mul_right _ (hc.trans ((Nat.le_succ n).trans (n_le_N p))))) _)

lemma changeQ_bits (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (i j : Axis I p r) : Fits 0 (changeQ σ τ i j) := by
  have h := transform_bound hm hp σ τ i j
  rw [←changeQ_eq,changeQ,Rat.cast_intCast] at h
  have ht : |intTransform σ τ i j| ≤ 1 := by exact_mod_cast h
  have hn : (intTransform σ τ i j).natAbs ≤ 1 := by rw [abs_le] at ht; omega
  constructor
  · simpa [changeQ] using hn
  · simp [changeQ]

lemma frameQ_bits (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r)
    (c : Choice I p r) (i j : Axis I p r) : Fits (rowBudget (N p)) (frameQ τ c i j) :=
  ((changeQ_bits hm hp _ _ _ _).mul (slackQ_bits I p _).inv).mono (by omega)

end Polar
end
end BasisSampling.Program

-- TileInputs
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def firstRows (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (j : Axis I p r) : Row d :=
  Row.linear univ (frameQ τ c j) (fun i => Row.project (e i))
def tileGaps (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r) (j : Axis I p r) : Row d :=
  Row.linear univ (changeQ σ τ j) (firstRows τ c e)
def tileCap (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r) : Row d :=
  (Row.scalar 1).minus (Row.linear univ
    (fun j => slackQ I p (pre σ.val j.val)) (tileGaps τ c e σ))
def tileData (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r) : RegionData d :=
  insert (tileCap τ c e σ) (univ.image (tileGaps τ c e σ))

variable (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r)

lemma firstRows_val (x : Vec d) (i : Axis I p r) :
    (firstRows τ c e i).val x = (frame τ c).mulVec (x ∘ e) i := by
  simp [firstRows,Row.val_linear,Matrix.mulVec,dotProduct]

lemma tileGaps_val (x : Vec d) (j : Axis I p r) :
    (tileGaps τ c e σ j).val x =
      (transform σ τ).mulVec ((frame τ c).mulVec (x ∘ e)) j := by
  simp only [tileGaps,Row.val_linear,changeQ_eq,firstRows_val]
  rfl

lemma tileCap_val (x : Vec d) :
    (tileCap τ c e σ).val x =
      1 - cost σ ((transform σ τ).mulVec ((frame τ c).mulVec (x ∘ e))) := by
  simp [tileCap,Row.val_linear,tileGaps_val,cost]

theorem tile_correct (hm : matroid I) (hp : Promised I p) (x : Vec d) :
    x ∈ feasible (tileData τ c e σ) ↔ x ∘ e ∈ tiles τ (frame τ c) σ := by
  simp only [feasible,Set.mem_ofPred_eq,tileData,Finset.forall_mem_insert,
    Finset.forall_mem_image,Finset.mem_univ,forall_const,tileGaps_val,tileCap_val,
    tiles,Set.mem_preimage,membership hm hp,sub_nonneg,and_comm]

lemma tile_count : (tileData τ c e σ).card ≤ Fintype.card (Axis I p r) + 1 := by
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) _

lemma within_box (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    {x : Vec d} (hx : x ∈ feasible (tileData τ c e σ)) (i : Axis I p r) :
    |x (e i)| ≤ 2 := by
  have hh := (tile_correct τ c e σ hm hp x).mp hx
  exact (shape hm hp hr τ c hn hs).bound (x ∘ e) hh.1 i

end Polar
end
end BasisSampling.Program

-- TileBudget
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def firstBudget (m : ℕ) := m*(rowBudget m+0+1)
def gapBudget (m : ℕ) := m*(0+firstBudget m+1)
def tileBudget (m : ℕ) := gapBudget m + (m*(rowBudget m+gapBudget m+1)+1)

variable (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r → Fin d) (σ : Admissible I p r)
include hm hp

lemma firstRows_size (i : Axis I p r) :
    (firstRows τ c e i).Bounded (firstBudget (N p)) := by
  refine (Row.linear_bits _ _ _ (fun j _ => frameQ_bits hm hp τ c i j)
    (fun j _ => Row.project_bits (e j))).mono ?_
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (axis_size I p r)

lemma gap_size (i : Axis I p r) :
    (tileGaps τ c e σ i).Bounded (gapBudget (N p)) := by
  refine (Row.linear_bits _ _ _ (fun j _ => changeQ_bits hm hp σ τ i j)
    (fun j _ => firstRows_size hm hp τ c e j)).mono ?_
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (axis_size I p r)

theorem tile_size : RowsAt (tileBudget (N p)) (tileData τ c e σ) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · have hh := Row.linear_bits univ (fun j : Axis I p r => slackQ I p (pre σ.val j.val))
      (tileGaps τ c e σ) (fun j _ => slackQ_bits I p _)
      (fun j _ => gap_size hm hp τ c e σ j)
    rw [card_univ] at hh
    have hw := Nat.mul_le_mul_right (rowBudget (N p)+gapBudget (N p)+1) (axis_size I p r)
    exact ((Row.Bounded.scalar (Fits.one 0)).minus hh).mono (by unfold tileBudget; omega)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact (gap_size hm hp τ c e σ j).mono (Nat.le_add_right _ _)

end Polar
end
end BasisSampling.Program

-- TileVolume
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}
variable {ι : Type} [Fintype ι]

theorem volume_renumber (e : ι ≃ Fin n) (p : RegionData n) (hp : caged p)
    {A : Set (Space ι)} (ha : MeasurableSet A)
    (he : ∀ x : Vec n, x ∈ feasible p ↔ x ∘ e ∈ A) :
    (volumeOf p:ℝ) = vol A := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hm : MeasurePreserving g.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm
  have h : feasible p = g.symm ⁻¹' A := Set.ext he
  rw [volumeOf_eq p hp,h,vol,vol,measureReal_def,measureReal_def,
    hm.measure_preimage ha.nullMeasurableSet]

lemma pull_volume {A B : Set (Space ι)} (ha : IsCompact A) (hb : IsCompact B)
    (c : Space ι) (r : ℝ) :
    MeasurableSet (pullPairs A B c r) ∧ vol (pullPairs A B c r) = transfer A B c r := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  have he : MeasurePreserving e volume (productVolume ι) :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℝ)).symm
  have hk := (pairs_compact ha hb c r).measurableSet
  refine ⟨hk.preimage e.measurable,?_⟩
  change (volume (e ⁻¹' pairs A B c r)).toReal = _
  rw [he.measure_preimage hk.nullMeasurableSet]
  rfl
end Compute
end BasisSampling.Geometry.Exact

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
variable (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (σ : Admissible I p r)

def tileQ := volumeOf (tileData τ c e σ)

lemma tileQ_eq (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    (tileQ τ c e σ:ℝ) = vol (tiles τ (frame τ c) σ) := by
  refine volume_renumber e _ ?_ ((tiling hm hp hr τ hn).compact σ).measurableSet
    (tile_correct τ c e σ hm hp)
  intro x hx j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact within_box τ c e σ hm hp hr hn hs hx i

lemma tileQ_size (hm : matroid I) (hp : Promised I p) :
    Fits (2^((d+(d+1)+4)*(d+1))*(tileBudget (N p)+1)) (tileQ τ c e σ) := by
  have hc : Fintype.card (Axis I p r) = d := (Fintype.card_congr e).trans (Fintype.card_fin d)
  exact volume_bits _ (hc ▸ tile_count τ c e σ) (tile_size hm hp τ c e σ)

end Polar
end
end BasisSampling.Program

-- CubeInputs
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}
variable {ι : Type} [Fintype ι]

def width (m : ℕ) : ℚ := 1/(8*(m:ℚ)^2)

lemma width_eq (m : ℕ) : (width m:ℝ) = radius m := by simp [width,radius]
lemma width_size (m : ℕ) : Fits (8+2*m) (width m) := by
  have h : Fits 8 8 := by simpa using Fits.nat 8
  rw [width,pow_two]
  exact ((Fits.one 0).div (h.mul ((Fits.nat m).mul (Fits.nat m)))).mono (by omega)

def diffRow (a b : Fin n) : Row n := (Row.project b).minus (Row.project a)
def loRow (m : ℕ) (a b : Fin n) := (diffRow a b).minus (Row.scalar (width m))
def hiRow (m : ℕ) (a b : Fin n) := (Row.scalar (3*width m)).minus (diffRow a b)
def proposalData (m : ℕ) (L R : ι → Fin n) : RegionData n :=
  (Finset.univ.image fun i => loRow m (L i) (R i)) ∪
  (Finset.univ.image fun i => hiRow m (L i) (R i))

lemma proposal_exact (m : ℕ) (L R : ι → Fin n) (x : Vec n) :
    x ∈ feasible (proposalData m L R) ↔
      x ∘ R ∈ cube (center ι m) (radius m) (x ∘ L) := by
  have h₁ (i : ι) : 0 ≤ (loRow m (L i) (R i)).val x ↔
      x (L i) + center ι m i - radius m ≤ x (R i) := by
    simp only [loRow,diffRow,Row.val_minus,Row.val_project,Row.val_scalar,width_eq,center]
    constructor <;> intro hx <;> linarith
  have h₂ (i : ι) : 0 ≤ (hiRow m (L i) (R i)).val x ↔
      x (R i) ≤ x (L i) + center ι m i + radius m := by
    simp only [hiRow,diffRow,Row.val_minus,Row.val_project,Row.val_scalar,width_eq,
      Rat.cast_mul,Rat.cast_ofNat,center]
    constructor <;> intro hx <;> linarith
  simp only [feasible,Set.mem_ofPred_eq,proposalData,Finset.forall_mem_union,
    Finset.forall_mem_image,Finset.mem_univ,forall_const,h₁,h₂]
  rfl

lemma proposal_count (m : ℕ) (L R : ι → Fin n) :
    (proposalData m L R).card ≤ Fintype.card ι + Fintype.card ι :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ)
      (Finset.card_image_le.trans_eq Finset.card_univ))

lemma proposal_size (m : ℕ) (L R : ι → Fin n) : RowsAt (13+2*m) (proposalData m L R) := by
  have h (i : ι) : (diffRow (L i) (R i)).Bounded 1 :=
    (Row.project_bits _).minus (Row.project_bits _)
  intro u hu
  rcases Finset.mem_union.mp hu with hl|hr
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact ((h i).minus (.scalar (width_size m))).mono (by omega)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    have hc : Fits 3 3 := by simpa using Fits.nat 3
    exact ((Row.Bounded.scalar (hc.mul (width_size m))).minus (h i)).mono (by omega)
end Compute
end BasisSampling.Geometry.Exact

-- PairInputs
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

variable (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ⊕ Axis I p r ≃ Fin d) (σ υ : Admissible I p r)

def pairData :=
  (tileData τ c (e ∘ Sum.inl) σ ∪ tileData τ c (e ∘ Sum.inr) υ) ∪
    proposalData (N p) (e ∘ Sum.inl) (e ∘ Sum.inr)

def pairBudget (m : ℕ) := tileBudget m + (13+2*m)

lemma pair_count : (pairData τ c e σ υ).card ≤ 4 * Fintype.card (Axis I p r) + 2 := by
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (Finset.card_union_le _ _)
    (proposal_count (N p) (e ∘ Sum.inl) (e ∘ Sum.inr))).trans
  have h := tile_count τ c (e ∘ Sum.inl) σ
  have g := tile_count τ c (e ∘ Sum.inr) υ
  omega

lemma pair_size (hm : matroid I) (hp : Promised I p) :
    RowsAt (pairBudget (N p)) (pairData τ c e σ υ) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h|h
  · rcases Finset.mem_union.mp h with hl|hr
    · exact (tile_size hm hp τ c (e ∘ Sum.inl) σ u hl).mono (Nat.le_add_right _ _)
    · exact (tile_size hm hp τ c (e ∘ Sum.inr) υ u hr).mono (Nat.le_add_right _ _)
  · exact (proposal_size (N p) (e ∘ Sum.inl) (e ∘ Sum.inr) u h).mono (Nat.le_add_left _ _)

lemma merge_rows (p q : RegionData d) (x : Vec d) :
    x ∈ feasible (p ∪ q) ↔ x ∈ feasible p ∧ x ∈ feasible q :=
  Finset.forall_mem_union

lemma pair_correct (hm : matroid I) (hp : Promised I p) (x : Vec d) :
    x ∈ feasible (pairData τ c e σ υ) ↔
      x ∘ e ∈ pullPairs (tiles τ (frame τ c) σ) (tiles τ (frame τ c) υ)
        (center _ (N p)) (radius (N p)) := by
  rw [pairData,merge_rows,merge_rows,tile_correct _ _ _ _ hm hp,
    tile_correct _ _ _ _ hm hp,proposal_exact]
  rfl

lemma pair_caged (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    caged (pairData τ c e σ υ) := by
  intro x hx j
  rw [pairData,merge_rows,merge_rows] at hx
  obtain ⟨i,rfl⟩ := e.surjective j
  rcases i with i|i
  · exact within_box τ c (e ∘ Sum.inl) σ hm hp hr hn hs hx.1.1 i
  · exact within_box τ c (e ∘ Sum.inr) υ hm hp hr hn hs hx.1.2 i

def pairQ := volumeOf (pairData τ c e σ υ)

theorem pairQ_eq (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    (pairQ τ c e σ υ:ℝ) = transfer (tiles τ (frame τ c) σ) (tiles τ (frame τ c) υ)
      (center _ (N p)) (radius (N p)) := by
  have ht := tiling hm hp hr τ hn
  obtain ⟨h,h'⟩ := pull_volume (ht.compact σ) (ht.compact υ) (center _ (N p)) (radius (N p))
  exact (volume_renumber e _ (pair_caged τ c e σ υ hm hp hr hn hs) h
    (pair_correct τ c e σ υ hm hp)).trans h'

def pairBits (k m : ℕ) := 2^((2*k+(4*k+2)+4)*(2*k+1))*(pairBudget m+1)

theorem pairQ_size (hm : matroid I) (hp : Promised I p) :
    Fits (pairBits (Fintype.card (Axis I p r)) (N p)) (pairQ τ c e σ υ) := by
  have he := (Fintype.card_congr e).trans (Fintype.card_fin d)
  rw [Fintype.card_sum,←two_mul] at he
  have hh := volume_bits _ (pair_count τ c e σ υ) (pair_size τ c e σ υ hm hp)
  unfold pairBits
  rw [he]
  exact hh

end Polar
end
end BasisSampling.Program

-- ExplicitMatrix
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

def cubeQ (m k : ℕ) := (2*width m)^k

def matrixEntry (m : ℕ) (T : α → RegionData n) (U : α → α → RegionData d) (i j : α) : ℚ :=
  let w := fun k => volumeOf (U i k) + volumeOf (U k i)
  let Z := 2 * volumeOf (T i) * cubeQ m n
  w j / Z + if i = j then 1 - (∑ k, w k)/Z else 0

def matrixDen (f : α → α → ℚ) := ∏ z : α × α, (f z.1 z.2).den
def matrixNum (f : α → α → ℚ) (i j : α) := (f i j).num.toNat * (matrixDen f / (f i j).den)

lemma cubeQ_eq (m : ℕ) {ι : Type} [Fintype ι] (e : ι ≃ Fin n) :
    (cubeQ m n:ℝ) = cubeVol ι (radius m) := by
  simp [cubeQ,cubeVol,width_eq,(Fintype.card_congr e).trans (Fintype.card_fin n)]

lemma cancel_volume (x w v u t : ℝ) (hu : 0 < u) (b : Prop) [Decidable b] :
    x / (2 * (u*v) * t) + (if b then 1 - w / (2 * (u*v)*t) else 0) =
    (x / (2 * v * t) + (if b then u - w / (2*v*t) else 0)) / u := by
  rw [add_div]
  split
  · rw [sub_div,div_self hu.ne']
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [zero_div]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

end Compute
end BasisSampling.Geometry.Exact

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
variable {l : ℕ} (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (f : Axis I p r ⊕ Axis I p r ≃ Fin l)

def entries := matrixEntry (N p) (tileData τ c e) (pairData τ c f)

theorem entries_exact (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) (i j : Admissible I p r) :
    (entries τ c e f i j:ℝ) = kernel τ c i j / stationary I p r i := by
  let K := tiles τ (frame τ c)
  let H := rounded τ (frame τ c)
  let M := joint K (center _ (N p)) (radius (N p))
  let v := cubeVol (Axis I p r) (radius (N p))
  let μ := stationary I p r
  have hh : (volumeOf (tileData τ c e i):ℝ) = μ i * vol H :=
    (tileQ_eq τ c e i hm hp hr hn hs).trans ((tiling hm hp hr τ hn).weights i)
  have he (k : Admissible I p r) :
      ((volumeOf (pairData τ c f i k) + volumeOf (pairData τ c f k i):ℚ):ℝ) = M i k := by
    rw [Rat.cast_add]
    exact congrArg₂ (· + ·) (pairQ_eq τ c f i k hm hp hr hn hs)
      (pairQ_eq τ c f k i hm hp hr hn hs)
  have hu : 0 < μ i := (flow hm hp hr τ c hn hs).pos i
  change _ = completed μ M (2*vol H*v) i j / μ i
  rw [completed]
  unfold entries matrixEntry
  dsimp only
  rw [Rat.cast_add,Rat.cast_div,apply_ite Rat.cast,Rat.cast_sub,Rat.cast_div,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one,
    hh,cubeQ_eq _ e]
  simp_rw [he]
  have hc := cancel_volume (M i j) (∑ k, M i k) (vol H) (μ i) v hu (i=j)
  by_cases h : i = j <;> simpa only [h,if_pos,if_neg] using hc

theorem entries_canonical (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) (i j : Admissible I p r) :
    entries τ c e f i j = fractions hm hp hr τ c hn (i,j) := by
  have h := (entries_exact τ c e f hm hp hr hn hs i j).trans
    (fraction_entry hm hp hr τ c hn i j).symm
  exact_mod_cast h

end Polar
end
end BasisSampling.Program

-- EntrySize
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

lemma Fits.pow {b : ℕ} {x : ℚ} (h : Fits b x) (t : ℕ) :
    Fits (t*b) (x^t) := by
  induction t with
  | zero => rw [pow_zero]; exact Fits.one _
  | succ t ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

lemma cubeQ_size (m k : ℕ) : Fits (k*(1+(8+2*m))) (cubeQ m k) :=
  (Fits.two.mul (width_size m)).pow k

variable {α : Type} [Fintype α] {d : ℕ}

def divisorBits (m k b : ℕ) := (1+b) + k*(1+(8+2*m))
def entryBits (m k s b h : ℕ) :=
  let Z := divisorBits m k b
  let w := h+h+1
  (w+Z) + (0+(s*(w+1)+Z)+1) + 1

theorem entry_bound [DecidableEq α] (m : ℕ) (T : α → RegionData n)
    (U : α → α → RegionData d) {b h : ℕ}
    (ht : ∀ i, Fits b (volumeOf (T i))) (hu : ∀ i j, Fits h (volumeOf (U i j)))
    (i j : α) :
    Fits (entryBits m n (Fintype.card α) b h) (matrixEntry m T U i j) := by
  have hw (k : α) := (hu i k).add (hu k i)
  have hz := (Fits.two.mul (ht i)).mul (cubeQ_size m n)
  have hs := Fits.sum Finset.univ _ (fun k _ => hw k)
  rw [Finset.card_univ] at hs
  unfold matrixEntry
  dsimp only
  apply ((hw j).div hz).add
  split
  · exact (Fits.one 0).sub (hs.div hz)
  · exact Fits.zero _

theorem den_bound (f : α → α → ℚ) {b : ℕ} (h : ∀ i j, Fits b (f i j)) :
    matrixDen f ≤ 2^(b*(Fintype.card α*Fintype.card α)) := by
  calc
    _ ≤ ∏ _ : α × α, 2^b := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun z _ => (h z.1 z.2).den)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod,←pow_mul]

theorem num_bound (f : α → α → ℚ) {b : ℕ} (h : ∀ i j, Fits b (f i j)) (i j : α) :
    matrixNum f i j ≤ 2^(b+b*(Fintype.card α*Fintype.card α)) := by
  rw [matrixNum,pow_add]
  have hw : (f i j).num.toNat ≤ (f i j).num.natAbs := by omega
  exact Nat.mul_le_mul (hw.trans (h i j).num) ((Nat.div_le_self _ _).trans (den_bound _ h))
end Compute
end BasisSampling.Geometry.Exact

-- MatrixSize
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
variable {l : ℕ} (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (f : Axis I p r ⊕ Axis I p r ≃ Fin l)
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))

theorem counted_matrix :
    (counted hm hp hr τ c hn hs).B = matrixDen (entries τ c e f) ∧
    (counted hm hp hr τ c hn hs).w = matrixNum (entries τ c e f) := by
  have he : fractions hm hp hr τ c hn =
      fun z => entries τ c e f z.1 z.2 :=
    funext fun z => (entries_canonical τ c e f hm hp hr hn hs z.1 z.2).symm
  simp only [counted,he]
  exact ⟨rfl,rfl⟩

def tileBits (k m : ℕ) := 2^((k+(k+1)+4)*(k+1))*(tileBudget m+1)
def rateBits (k m s : ℕ) := entryBits m k s (tileBits k m) (pairBits k m)
def denomBits (k m s : ℕ) := rateBits k m s*(s*s)

include hm hp in
lemma entries_size (i j : Admissible I p r) :
    Fits (rateBits d (N p) (Fintype.card (Admissible I p r))) (entries τ c e f i j) := by
  have hu (i j) : Fits (pairBits d (N p)) (volumeOf (pairData τ c f i j)) := by
    have hh := pairQ_size τ c f i j hm hp
    rw [(Fintype.card_congr e).trans (Fintype.card_fin d)] at hh
    exact hh
  exact entry_bound _ _ _ (fun i => tileQ_size τ c e i hm hp) hu i j

theorem counted_bound :
    let k := Fintype.card (Axis I p r)
    let s := Fintype.card (Admissible I p r)
    let t := counted hm hp hr τ c hn hs
    t.B ≤ 2^denomBits k (N p) s ∧
      ∀ i j, t.w i j ≤ 2^(rateBits k (N p) s + denomBits k (N p) s) := by
  let e := Fintype.equivFin (Axis I p r)
  let f := Fintype.equivFin (Axis I p r ⊕ Axis I p r)
  have he := entries_size τ c e f hm hp
  obtain ⟨hd,hw⟩ := counted_matrix τ c e f hm hp hr hn hs
  dsimp only
  rw [hd,hw]
  exact ⟨den_bound _ he,num_bound _ he⟩

end Polar
end
end BasisSampling.Program

-- BitScale
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def Scale (m a x : ℕ) := x ≤ 2^(a*m^2)
namespace Scale
variable {m a b x y : ℕ}

lemma mono (h : Scale m a x) (hab : a ≤ b) : Scale m b x :=
  h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab))

lemma weaken (h : Scale m a x) (hy : y ≤ x) : Scale m a y := hy.trans h

lemma expo (ha : x ≤ a*m^2) : Scale m a (2^x) :=
  Nat.pow_le_pow_right (by decide) ha

lemma small (hm : 1 ≤ m) (x : ℕ) : Scale m x x := by
  apply (@Nat.lt_two_pow_self x).le.trans
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by positivity))

lemma self (hm : 1 ≤ m) : Scale m 1 m := by
  exact (@Nat.lt_two_pow_self m).le.trans
    (Nat.pow_le_pow_right (by decide) (by nlinarith))

lemma zero : Scale m 0 0 := Nat.zero_le _
lemma one : Scale m 0 1 := Nat.one_le_two_pow

lemma mul (h : Scale m a x) (g : Scale m b y) : Scale m (a+b) (x*y) := by
  unfold Scale at *
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul h g

lemma add (hm : 1 ≤ m) (h : Scale m a x) (g : Scale m b y) :
    Scale m (max a b+1) (x+y) := by
  have hh : x+y ≤ 2^((max a b)*m^2) * 2 := by
    rw [Nat.mul_two]
    exact Nat.add_le_add (h.mono (le_max_left _ _)) (g.mono (le_max_right _ _))
  apply hh.trans
  rw [←pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (by nlinarith) _

lemma pow (h : Scale m a x) (k : ℕ) : Scale m (a*k) (x^k) := by
  unfold Scale at *
  rw [Nat.mul_right_comm a k,pow_mul]
  exact Nat.pow_le_pow_left h k

lemma transfer {l : ℕ} (h : Scale m a x) (hl : m ≤ 2*l) : Scale l (4*a) x := by
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hl 2)).trans_eq (by ring)
end Scale

end Polar
end
end BasisSampling.Program

-- VolumeScale
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
namespace Scale
variable {m k : ℕ}

lemma tile (hm : 1 ≤ m) : Scale m 18 (tileBudget m) := by
  have t := self hm
  have h : Scale m 5 (rowBudget m) := ((t.add hm (t.mul (t.add hm one))).add hm one)
  have f : Scale m 8 (firstBudget m) := t.mul ((h.add hm zero).add hm one)
  have g : Scale m 11 (gapBudget m) := t.mul ((zero.add hm f).add hm one)
  exact (g.add hm ((t.mul ((h.add hm g).add hm one)).add hm one)).mono (by decide)

lemma volume_tile (hm : 1 ≤ m) (hk : k ≤ m) : Scale m 34 (tileBits k m) := by
  have hw : (k+(k+1)+4)*(k+1) ≤ 14*m^2 := by
    calc
      _ ≤ (7*m)*(2*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  exact ((expo hw).mul ((tile hm).add hm one)).mono (by decide)

lemma volume_pair (hm : 1 ≤ m) (hk : k ≤ m) : Scale m 60 (pairBits k m) := by
  have hw : (2*k+(4*k+2)+4)*(2*k+1) ≤ 36*m^2 := by
    calc
      _ ≤ (12*m)*(3*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hp := (tile hm).add hm ((small hm 13).add hm ((small hm 2).mul (self hm)))
  exact ((expo hw).mul (hp.add hm one)).mono (by decide)

lemma divisor (hm : 1 ≤ m) (hk : k ≤ m) :
    Scale m 36 (divisorBits m k (tileBits k m)) := by
  have h := (small hm 8).add hm ((small hm 2).mul (self hm))
  exact ((small hm 1).add hm (volume_tile hm hk)).add hm
    (((self hm).weaken hk).mul ((small hm 1).add hm h))

lemma matrix (hm : 1 ≤ m) (hk : k ≤ m) {s : ℕ} (hs : Scale m 1 s) :
    Scale m 104 (rateBits k m s) := by
  have hp := volume_pair hm hk
  have hw := (hp.add hm hp).add hm (small hm 1)
  have hz := divisor hm hk
  have he := (zero.add hm ((hs.mul (hw.add hm (small hm 1))).add hm hz)).add hm (small hm 1)
  exact (((hw.add hm hz).add hm he).add hm (small hm 1)).mono (by decide)
end Scale
end Polar
end
end BasisSampling.Program

-- TrialSize
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Rare BitsDraw

lemma order_scale (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Scale (N p) 1 (Fintype.card (Admissible I p r)) := by
  have hh : Fintype.card (Admissible I p r) ≤ Fintype.card (Order n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  apply (Scale.expo (show n^2 ≤ 1*N p^2 by
    rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_of_succ_le (n_le_N p)) _)).weaken
  exact hh.trans (card_bound n)

lemma steps_scale (p : Fin n → ℚ) : Scale (N p) 48 (stepsNeeded p (precise (encode p))) := by
  have hm : 1 ≤ N p := by unfold N; omega
  have h := Scale.self hm
  have hb : Scale (N p) 16 65536 :=
    (Scale.expo (show 16 ≤ 16*N p^2 from Nat.le_mul_of_pos_right _ (by positivity))).weaken
      (by decide)
  have hc : Scale (N p) 3 (precise (encode p)) :=
    (h.weaken (show (encode p).length+2 ≤ N p by unfold N; omega)).pow 3
  have hd := (Scale.small hm 4).mul (h.pow 2)
  have he := (Scale.small hm 2).mul ((hd.add hm hc).add hm (Scale.small hm 1))
  exact (he.mul ((hb.mul (h.pow 3)).pow 2)).mono (by decide)

lemma denom_scale (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Scale (N p) 106 (denomBits (Fintype.card (Axis I p r)) (N p)
      (Fintype.card (Admissible I p r))) := by
  have h := order_scale I p r
  have hm : 1 ≤ N p := by unfold N; omega
  have ha := Scale.matrix hm (axis_size I p r) h
  have hb := ha.mul (h.mul h)
  unfold denomBits
  exact hb.mono (by decide)

lemma target_scale (p : Fin n → ℚ) :
    Scale (N p) 6 (n^2 + 2*N p^2*2^(n^2)) := by
  have hm : 1 ≤ N p := by unfold N; omega
  have h := Scale.self hm
  have hn := Nat.le_of_succ_le (n_le_N p)
  have e := Scale.expo (show n^2 ≤ 1*N p^2 by
    rw [one_mul]; exact Nat.pow_le_pow_left hn _)
  have ha := (h.weaken hn).pow 2
  have hb := ((Scale.small hm 2).mul (h.pow 2)).mul e
  have hh := ha.add hm hb
  exact hh.mono (by decide)

lemma input_scale (p : Fin n → ℚ) : N p ≤ 2*((encode p).length+2) := by
  have h := dimension_le p
  unfold N
  omega

variable (τ : Admissible I p r) (c : Choice I p r)
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))

theorem denominator_size :
    (counted hm hp hr τ c hn hs).B ≤ 2^(2^(424*((encode p).length+2)^2)) :=
  (counted_bound τ c hm hp hr hn hs).1.trans (Nat.pow_le_pow_right (by decide)
    ((denom_scale I p r).transfer (input_scale p)))

theorem trial_size (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs) :
    let t := counted hm hp hr τ c hn hs
    let x := encode p
    (t.table hm hp hr (precise x) xs hu hall).bits ≤ 2^(624*(x.length+2)^2) := by
  have h := (counted hm hp hr τ c hn hs).repair_bits hm hp hr
    (precise (encode p)) xs hu hall (counted_bound τ c hm hp hr hn hs).1
  have h₀ : 1 ≤ N p := by unfold N; omega
  have hh := (Scale.one.add h₀ (denom_scale I p r)).mul (steps_scale p)
  have he := ((target_scale p).add h₀ hh).transfer (input_scale p)
  exact h.trans (show Scale ((encode p).length+2) 624 _ from he.mono (by decide))

end Polar
end
end BasisSampling.Program

-- DecoderClock
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Rare BitsDraw

lemma poly_lower (a b L : ℕ) : (1:ℝ) ≤ poly a b L := by
  have hh : 0 < poly a b L := by unfold poly; positivity
  exact_mod_cast (show 1 ≤ poly a b L from hh)

lemma five_lower (L : ℕ) : (5:ℕ) ≤ 5*(L+2)^2 :=
  Nat.le_mul_of_pos_right _ (by positivity)

set_option maxRecDepth 3000 in
lemma pay_decoder (L a b K s d k : ℕ)
    (hs : Scale (L+2) K s) (hd : Scale (L+2) K d)
    (hk : k ≤ 2^(624*(L+2)^2)) :
    2*(s:ℝ) + drawCost k d ≤ costly a b (max K 624 + 5) L := by
  let v : ℝ := 2^(max K 624 * (L+2)^2)
  have sw : (s:ℝ) ≤ v := by
    unfold v
    exact_mod_cast (show s ≤ _ from hs.mono (le_max_left K 624))
  have dw : (d:ℝ) ≤ v := by
    unfold v
    exact_mod_cast (show d ≤ _ from hd.mono (le_max_left K 624))
  have kw : (k:ℝ) ≤ v := by
    unfold v
    have hh : Scale (L+2) 624 k := hk
    exact_mod_cast (show k ≤ _ from hh.mono (le_max_right K 624))
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have hp := poly_lower a b L
  have h₀ := five_lower L
  calc
    _ ≤ v*32 := by unfold drawCost; linarith only [hv,sw,dw,kw]
    _ ≤ 2^((max K 624 + 5)*(L+2)^2) := by
      rw [Nat.add_mul,pow_add]
      exact mul_le_mul_of_nonneg_left
        (le_trans (show (32:ℝ) ≤ 2^(5:ℕ) by norm_num) (pow_le_pow_right₀ (by norm_num) h₀)) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

variable {Q R S : Type}
def Executions (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hm : matroid I) (hp : Promised I p) :=
  let r := chainOrder I p
  let τ := BitsDraw.ref I p r
  let hr := maximal_order hm hp
  ∃ (c : Choice I p r) (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let z := counted hm hp hr τ c hn hs
    let x := encode p
    let q := precise x
    let t := z.table hm hp hr q xs hu hall
    Draw A (ask I) x false (z.approx q) (poly a b x.length) ∧
    ∃ (y : Bits) (v : Bool) (s d : ℕ),
      Exec U (ask I) (buffer x false []) (state y v t.bits []) s ∧
      Decoder P (ask I) t y v d ∧ Scale (x.length+2) K s ∧ Scale (x.length+2) K d

theorem reduce_to_executions [Fintype Q] [Fintype R] [Fintype S]
    (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p), Executions A U P a b K I p hm hp) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_programs A U P a b (max K 624+5)
  intro n hn I p hm hp
  obtain ⟨c,hc,hs,xs,hu,hall,ha,y,v,s,d,he,hd,hs',hd'⟩ := h n hn I p hm hp
  refine ⟨c,hc,hs,xs,hu,hall,ha,y,v,s,d,he,hd,pay_decoder _ _ _ _ _ _ _ hs' hd' ?_⟩
  exact trial_size _ c hm hp (maximal_order hm hp) hc hs xs hu hall

end Polar
end
end BasisSampling.Program

-- BinaryTest
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

abbrev Grid (n b : ℕ) := Fin n → Fin b
def score (u : Row n) (i : Grid n b) : ℚ := b*u.bias + ∑ j, u.coef j * (i j).val
def variation (u : Row n) := ∑ j, |u.coef j|
def ambiguous (u : Row n) (i : Grid n b) : Prop :=
  0 < variation u ∧ |score u i| ≤ variation u
instance (u : Row n) (i : Grid n b) : Decidable (ambiguous u i) := by
  unfold ambiguous
  infer_instance
def test (u : Row n) (i : Grid n b) : Option Bool :=
  if ambiguous u i then none else some (decide (0 ≤ score u i))
def box (i : Grid n b) : Set (Vec n) :=
  {x | ∀ j, (i j).val ≤ (b:ℝ)*x j ∧ (b:ℝ)*x j < (i j).val+1}

lemma score_error (u : Row n) (i : Grid n b) {x : Vec n} (hx : x ∈ box i) :
    |(b:ℝ)*u.val x - score u i| ≤ (variation u:ℝ) := by
  have he : (b:ℝ)*u.val x - score u i =
      ∑ j, (u.coef j:ℝ) * ((b:ℝ)*x j - (i j).val) := by
    simp only [score,Row.val,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_natCast,
      mul_add,Finset.mul_sum,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he,variation,Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  obtain ⟨hl,hu⟩ := hx j
  rw [abs_mul,Rat.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem exact_test (hb : 0 < b) (u : Row n) (i : Grid n b) {v : Bool}
    (ht : test u i = some v) {x : Vec n} (hx : x ∈ box i) :
    v = true ↔ 0 ≤ u.val x := by
  unfold test at ht
  split at ht
  · contradiction
  next h =>
    obtain rfl := Option.some.inj ht
    rw [decide_eq_true_eq]
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have hh := abs_le.mp (score_error u i hx)
    by_cases hz : 0 < variation u
    · have hq : (variation u:ℝ) < |(score u i:ℝ)| := by
        have h' := lt_of_not_ge (fun hl => h ⟨hz,hl⟩)
        exact_mod_cast h'
      rcases lt_or_ge (score u i) 0 with hs|hs
      · have hv : (score u i:ℝ) < 0 := by exact_mod_cast hs
        rw [abs_of_neg hv] at hq
        have hn : u.val x < 0 := neg_of_mul_neg_right (by linarith : (b:ℝ)*u.val x < 0) hb'.le
        simp [not_le.mpr hs,not_le.mpr hn]
      · have hv : 0 ≤ (score u i:ℝ) := by exact_mod_cast hs
        rw [abs_of_nonneg hv] at hq
        have hn : 0 ≤ u.val x := nonneg_of_mul_nonneg_right
          (by linarith : 0 ≤ (b:ℝ)*u.val x) hb'
        simp [hs,hn]
    · have hv : (variation u:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hz
      have he : (score u i:ℝ) = (b:ℝ)*u.val x := by linarith
      rw [←Rat.cast_nonneg (K:=ℝ),he,mul_nonneg_iff_of_pos_left hb']

end Binary
end BasisSampling.Geometry.Exact

-- ShortIntervals
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

lemma choose_axis (u : Row n) (hu : 0 < variation u) :
    ∃ j, 0 < |u.coef j| ∧ variation u ≤ (n:ℚ)*|u.coef j| := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [variation,h] at hu
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |u.coef j|) hn
  have he : variation u ≤ (n:ℚ)*|u.coef j| := calc
    _ ≤ ∑ _ : Fin n, |u.coef j| := Finset.sum_le_sum hj
    _ = _ := by simp
  exact ⟨j,pos_of_mul_pos_right (hu.trans_le he) (by positivity),he⟩

lemma score_diff (u : Row n) (i : Grid n b) (j : Fin n) (r s : Fin b) :
    score u (Function.update i j r) - score u (Function.update i j s) =
      u.coef j * ((r.val:ℚ)-s.val) := by
  rw [score,score,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [mul_sub]
  · intro l _ hl
    simp [Function.update_of_ne hl]

lemma short_interval (u : Row n) (i : Grid n b) (j : Fin n) (r s : Fin b)
    (hj : 0 < |u.coef j|) (h : variation u ≤ (n:ℚ)*|u.coef j|)
    (hr : ambiguous u (Function.update i j r)) (hs : ambiguous u (Function.update i j s)) :
    r.val ≤ s.val + 2*n := by
  have hh : |u.coef j| * |(r.val:ℚ)-s.val| ≤ |u.coef j| * (2*n) := calc
    _ = |score u (Function.update i j r) - score u (Function.update i j s)| := by
      rw [score_diff,abs_mul]
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [hr.2,hs.2,h])
  have he := (le_abs_self _).trans ((mul_le_mul_iff_right₀ hj).mp hh)
  have he' : (r.val:ℚ) ≤ s.val + 2*(n:ℚ) := by linarith only [he]
  exact_mod_cast he'

lemma short_set (s : Finset (Fin b)) (k : ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i.val ≤ j.val + k) :
    s.card ≤ k+1 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s Fin.val hs
  apply Finset.card_le_card_of_injOn (fun i => i.val - j.val)
    (t := Finset.range (k+1)) ?_ ?_ |>.trans
  · exact Finset.card_range _ |>.le
  · intro i hi
    have hh := h i hi j hj
    exact Finset.mem_range.mpr (show i.val-j.val < k+1 by omega)
  · intro i hi l hl he
    have hh := hmin i hi
    have hh' := hmin l hl
    dsimp only at he
    exact Fin.ext (by omega)

lemma section_bound (u : Row n) (i : Grid n b) (j : Fin n)
    (hj : 0 < |u.coef j|) (h : variation u ≤ (n:ℚ)*|u.coef j|) :
    (Finset.univ.filter (fun r => ambiguous u (Function.update i j r))).card ≤ 2*n+1 := by
  apply short_set
  intro r hr s hs
  exact short_interval u i j r s hj h (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2

end Binary
end BasisSampling.Geometry.Exact

-- GridCount
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

def exchange (j : Fin n) (p : Grid n b × Fin b) :=
  (Function.update p.1 j p.2, p.1 j)

lemma involutive (j : Fin n) : Function.Involutive (exchange (b:=b) j) := by
  intro p
  simp [exchange]

def bad (u : Row n) (b : ℕ) :=
  Finset.univ.filter (fun i : Grid n b => ambiguous u i)

lemma count_axis (s : Finset (Grid n b)) (j : Fin n) :
    s.card*b = ∑ i : Grid n b, (Finset.univ.filter
      (fun r : Fin b => Function.update i j r ∈ s)).card := by
  let f := fun p : Grid n b × Fin b => if p.1 ∈ s then (1:ℕ) else 0
  let e := (involutive (b:=b) j).toPerm
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have h : (∑ i : Grid n b, if i ∈ s then (1:ℕ) else 0) = s.card := by
        rw [←Finset.sum_filter]
        simp
      change s.card*b = ∑ _ : Fin b, ∑ i : Grid n b, if i ∈ s then (1:ℕ) else 0
      simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]
    _ = ∑ p, f (e p) := (Equiv.sum_comp e f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ r : Fin b, if Function.update i j r ∈ s then (1:ℕ) else 0) = _
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem bad_bound (u : Row n) (b : ℕ) :
    (bad u b).card * b ≤ Fintype.card (Grid n b)*(2*n+1) := by
  by_cases hu : 0 < variation u
  · obtain ⟨j,hj,h⟩ := choose_axis u hu
    rw [count_axis _ j]
    calc
      _ ≤ ∑ _ : Grid n b, (2*n+1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [bad] using section_bound u i j hj h
      _ = _ := by simp
  · simp [bad,ambiguous,hu]

def unresolved (s : RegionData n) (b : ℕ) := s.biUnion fun u => bad u b

lemma unresolved_iff (s : RegionData n) (i : Grid n b) :
    i ∈ unresolved s b ↔ ∃ u ∈ s, test u i = none := by
  simp [unresolved,bad,test]

theorem union_bound (s : RegionData n) (b : ℕ) :
    (unresolved s b).card * b ≤ Fintype.card (Grid n b)*(s.card*(2*n+1)) := by
  calc
    _ ≤ (∑ u ∈ s, (bad u b).card) * b := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ u ∈ s, (bad u b).card * b := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ s, Fintype.card (Grid n b)*(2*n+1) :=
      Finset.sum_le_sum fun u _ => bad_bound u b
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_left_comm]

end Binary
end BasisSampling.Geometry.Exact

-- GridBoxes
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section

def unit (n : ℕ) := Set.univ.pi (fun _ : Fin n => Set.Ico (0:ℝ) 1)

lemma box_eq (hb : 0 < b) (i : Grid n b) :
    box i = Set.univ.pi (fun j => Set.Ico ((i j).val/(b:ℝ)) (((i j).val+1)/(b:ℝ))) := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  ext x
  simp only [box,Set.mem_ofPred_eq,Set.mem_univ_pi,Set.mem_Ico,div_le_iff₀' hh,lt_div_iff₀' hh]

lemma box_measurable (hb : 0 < b) (i : Grid n b) : MeasurableSet (box i) := by
  rw [box_eq hb]
  exact MeasurableSet.univ_pi (fun j => measurableSet_Ico)

lemma box_inside (hb : 0 < b) (i : Grid n b) : box i ⊆ unit n := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  intro x hx
  apply Set.mem_univ_pi.mpr
  intro j
  obtain ⟨hl,hu⟩ := hx j
  have he : ((i j).val:ℝ)+1 ≤ b := by exact_mod_cast (i j).isLt
  have hn : 0 ≤ (b:ℝ)*x j := (Nat.cast_nonneg _).trans hl
  exact ⟨nonneg_of_mul_nonneg_right hn hh,(mul_lt_mul_iff_right₀ hh).mp
    (by simpa using hu.trans_le he)⟩

lemma grid_partition (hb : 0 < b) : (⋃ i : Grid n b, box i) = unit n := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  apply Set.Subset.antisymm (Set.iUnion_subset (box_inside hb))
  intro x hx
  have ht := Set.mem_univ_pi.mp hx
  have hn (j) : 0 ≤ (b:ℝ)*x j := mul_nonneg hh.le (ht j).1
  have hl (j) : ⌊(b:ℝ)*x j⌋₊ < b :=
    (Nat.floor_lt (hn j)).mpr (by simpa using mul_lt_mul_of_pos_left (ht j).2 hh)
  let i : Grid n b := fun j => ⟨_,hl j⟩
  exact Set.mem_iUnion.mpr ⟨i,fun j => ⟨Nat.floor_le (hn j),Nat.lt_floor_add_one _⟩⟩

lemma box_disjoint {i j : Grid n b} (h : i ≠ j) : Disjoint (box i) (box j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply h
  funext k
  apply Fin.ext
  have h₁ : (i k).val < (j k).val+1 := by exact_mod_cast (hx k).1.trans_lt (hy k).2
  have h₂ : (j k).val < (i k).val+1 := by exact_mod_cast (hy k).1.trans_lt (hx k).2
  omega

lemma box_measure (hb : 0 < b) (i : Grid n b) :
    volume (box i) = ENNReal.ofReal ((b:ℝ)⁻¹)^n := by
  rw [box_eq hb,volume_pi_pi]
  have h (j : Fin n) : volume (Set.Ico ((i j).val/(b:ℝ)) (((i j).val+1)/(b:ℝ))) =
      ENNReal.ofReal ((b:ℝ)⁻¹) := by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [h]
  simp

lemma box_volume (hb : 0 < b) (i : Grid n b) :
    vol (box i) = 1/(b:ℝ)^n := by
  rw [vol,measureReal_def,box_measure hb,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
  simp [one_div]

lemma volume_union (hb : 0 < b) (s : Finset (Grid n b)) :
    vol (⋃ i ∈ s, box i) = (s.card:ℝ)/(b:ℝ)^n := by
  have hd : (s:Set (Grid n b)).PairwiseDisjoint box := fun _ _ _ _ h => box_disjoint h
  have hn (i : Grid n b) (_ : i ∈ s) : volume (box i) ≠ ⊤ := by rw [box_measure hb]; finiteness
  have hv := measureReal_biUnion_finset hd (fun i _ => box_measurable hb i) hn
  change vol (⋃ i ∈ s, box i) = ∑ i ∈ s, vol (box i) at hv
  rw [hv]
  simp [box_volume hb,div_eq_mul_inv]

end
end Binary
end BasisSampling.Geometry.Exact

-- AffinePlan
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

inductive Plan (n : ℕ) (α : Type) where
  | leaf (a : α)
  | ask (u : Row n) (yes no : Plan n α)

namespace Plan
variable {α : Type}

def depth : Plan n α → ℕ
  | .leaf _ => 0
  | .ask _ t s => max t.depth s.depth + 1

def forms : Plan n α → RegionData n
  | .leaf _ => ∅
  | .ask u t s => insert u (t.forms ∪ s.forms)

noncomputable def answer : Plan n α → Vec n → α
  | .leaf a, _ => a
  | .ask u t s, x => if 0 ≤ u.val x then t.answer x else s.answer x

def probe : Plan n α → Grid n b → Option α
  | .leaf a, _ => some a
  | .ask u t s, i => match test u i with
    | none => none
    | some true => t.probe i
    | some false => s.probe i

lemma forms_count (t : Plan n α) : t.forms.card + 1 ≤ 2^t.depth := by
  induction t with
  | leaf a => simp [forms,depth]
  | ask u t s ht hs =>
    have h := Finset.card_insert_le u (t.forms ∪ s.forms)
    have hh := Finset.card_union_le t.forms s.forms
    have hu := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left t.depth s.depth))
    have hv := hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right t.depth s.depth))
    rw [forms,depth,pow_succ]
    omega

lemma probe_correct (hb : 0 < b) (t : Plan n α) (i : Grid n b) {a : α} (ha : t.probe i = some a)
    {x : Vec n} (hx : x ∈ box i) : t.answer x = a := by
  induction t with
  | leaf v => exact Option.some.inj ha
  | ask u t s ht hs =>
    rw [probe] at ha
    cases h : test u i with
    | none => simp [h] at ha
    | some v =>
      simp only [answer,←exact_test hb u i h hx]
      cases v
      · simp only [Bool.false_eq_true,if_false]
        exact hs (by simpa [h] using ha)
      · simp only [if_true]
        exact ht (by simpa [h] using ha)

lemma probe_none (t : Plan n α) (i : Grid n b) (ha : t.probe i = none) :
    i ∈ unresolved t.forms b := by
  rw [unresolved_iff]
  induction t with
  | leaf v => contradiction
  | ask u t s ht hs =>
    rw [probe] at ha
    rw [forms]
    cases h : test u i with
    | none => exact ⟨u,by simp,h⟩
    | some v =>
      cases v
      · obtain ⟨w,hw,he⟩ := hs (by simpa [h] using ha)
        exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_union_right _ hw),he⟩
      · obtain ⟨w,hw,he⟩ := ht (by simpa [h] using ha)
        exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_union_left _ hw),he⟩

lemma answer_measurable (t : Plan n α) (a : α) : MeasurableSet {x | t.answer x = a} := by
  induction t with
  | leaf z =>
    by_cases h : z = a <;> simp [answer,h]
  | ask u t s ht hs =>
    have hm : MeasurableSet {x | 0 ≤ u.val x} :=
      (isClosed_le continuous_const u.affine.cont).measurableSet
    have h : {x | (ask u t s).answer x = a} =
        ({x | 0 ≤ u.val x} ∩ {x | t.answer x = a}) ∪
        ({x | 0 ≤ u.val x}ᶜ ∩ {x | s.answer x = a}) := by
      ext x
      by_cases h : 0 ≤ u.val x <;> simp [answer,h]
    rw [h]
    exact (hm.inter ht).union (hm.compl.inter hs)

end Plan
end Binary
end BasisSampling.Geometry.Exact

-- LeafProbability
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
open scoped Classical

lemma unit_measurable (n : ℕ) : MeasurableSet (unit n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma unit_measure (n : ℕ) : volume (unit n) = 1 := by
  rw [unit,volume_pi_pi]
  simp [Real.volume_Ico]

lemma unit_finite {s : Set (Vec n)} (h : s ⊆ unit n) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [unit_measure]; exact ENNReal.one_ne_top) (measure_mono h)

def part (s : Finset (Grid n b)) := ⋃ i ∈ s, box i
lemma part_inside (hb : 0 < b) (s : Finset (Grid n b)) : part s ⊆ unit n :=
  Set.iUnion_subset fun i => Set.iUnion_subset fun _ => box_inside hb i
lemma part_mem {s : Finset (Grid n b)} {x : Vec n} :
    x ∈ part s ↔ ∃ i ∈ s, x ∈ box i := by simp [part]

namespace Plan
variable {α : Type}
def region (t : Plan n α) (a : α) := unit n ∩ {x | t.answer x = a}
def chance (t : Plan n α) (a : α) := vol (t.region a)
def hits (t : Plan n α) (a : α) (b : ℕ) :=
  Finset.univ.filter (fun i : Grid n b => t.probe i = some a)
def pending (t : Plan n α) (b : ℕ) :=
  Finset.univ.filter (fun i : Grid n b => t.probe i = none)

lemma hits_subset (hb : 0 < b) (t : Plan n α) (a : α) :
    part (t.hits a b) ⊆ t.region a := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := part_mem.mp hx
  exact ⟨box_inside hb i hx,t.probe_correct hb i (Finset.mem_filter.mp hi).2 hx⟩

lemma region_subset (hb : 0 < b) (t : Plan n α) (a : α) :
    t.region a ⊆ part (t.hits a b ∪ t.pending b) := by
  rintro x ⟨hx,he⟩
  rw [←grid_partition hb] at hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  refine part_mem.mpr ⟨i,?_,hi⟩
  cases h : t.probe i with
  | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  | some z =>
    have hz : z = a := (t.probe_correct hb i h hi).symm.trans he
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz ▸ h⟩)

theorem chance_bounds (hb : 0 < b) (t : Plan n α) (a : α) :
    ((t.hits a b).card:ℝ)/(b:ℝ)^n ≤ t.chance a ∧
    t.chance a ≤ ((t.hits a b).card+(t.pending b).card:ℝ)/(b:ℝ)^n := by
  have hh : t.region a ⊆ unit n := Set.inter_subset_left
  constructor
  · rw [←volume_union hb]
    exact measureReal_mono (hits_subset hb t a) (unit_finite hh)
  · refine (measureReal_mono (region_subset hb t a) (unit_finite (part_inside hb _))).trans ?_
    change vol (⋃ i ∈ (t.hits a b ∪ t.pending b), box i) ≤ _
    rw [volume_union hb]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)

theorem delay_count (t : Plan n α) (b : ℕ) :
    (t.pending b).card*b ≤ b^n * (2^t.depth * (2*n+1)) := by
  have he : t.pending b ⊆ unresolved t.forms b :=
    fun i hi => t.probe_none i (Finset.mem_filter.mp hi).2
  have hh := union_bound t.forms b
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  exact ((Nat.mul_le_mul_right _ (Finset.card_le_card he)).trans hh).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_succ_le t.forms_count)))

end Plan
end
end Binary
end BasisSampling.Geometry.Exact

-- ComparisonTail
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open Filter Topology
variable {α : Type}

def threshold (t : Plan n α) := t.depth + 2*n
def delay (t : Plan n α) (k : ℕ) :=
  ((t.pending (2^k)).card:ℝ) / ((2^k:ℕ):ℝ)^n
def forced (t : Plan n α) (a : α) (k : ℕ) :=
  ((t.hits a (2^k)).card:ℝ) / ((2^k:ℕ):ℝ)^n

lemma delay_nn (t : Plan n α) (k : ℕ) : 0 ≤ t.delay k := by
  unfold delay
  positivity

lemma delay_one (t : Plan n α) (k : ℕ) : t.delay k ≤ 1 := by
  have hh := Finset.card_le_univ (t.pending (2^k))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  rw [delay,div_le_one (by positivity)]
  exact_mod_cast hh

lemma delay_tail (t : Plan n α) (l : ℕ) :
    t.delay (l+t.threshold) ≤ (1/2:ℝ)^l := by
  let b := 2^(l+t.threshold)
  have hc : 2^t.depth * (2*n+1) ≤ 2^t.threshold := by
    rw [threshold,pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have he : b = 2^l * 2^t.threshold := pow_add _ _ _
  have hh : (t.pending b).card * 2^l ≤ b^n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t.threshold)
    rw [Nat.mul_assoc,←he]
    exact (delay_count t b).trans (Nat.mul_le_mul_left _ hc)
  rw [delay,one_div,inv_pow,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hh

theorem forced_bounds (t : Plan n α) (a : α) (k : ℕ) :
    t.forced a k ≤ t.chance a ∧ t.chance a ≤ t.forced a k + t.delay k := by
  simpa only [add_div,forced,delay] using chance_bounds (Nat.two_pow_pos k) t a

theorem geometric_limit (t : Plan n α) (a : α) :
    Tendsto (fun l => t.forced a (l+t.threshold)) atTop (𝓝 (t.chance a)) := by
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h : Tendsto (fun l : ℕ => t.chance a - (1/2:ℝ)^l) atTop (𝓝 (t.chance a)) := by
    simpa using (tendsto_const_nhds (x:=t.chance a) (f:=atTop (α:=ℕ))).sub hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro l
    have hu := (forced_bounds t a (l+t.threshold)).2
    exact sub_le_iff_le_add.mpr (hu.trans (add_le_add_right (delay_tail t l) _))
  · intro l
    exact (forced_bounds t a _).1

end Plan
end
end Binary
end BasisSampling.Geometry.Exact

-- ExpectedStage
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
variable {α : Type}

def momentPrice (d l : ℕ) := ((l:ℝ)+1)^d * (1/2:ℝ)^l
lemma summable_price (d : ℕ) : Summable (momentPrice d) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one d
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have he := ((summable_nat_add_iff 1).mpr hh).mul_right 2
  refine he.congr ?_
  intro l
  simp only [momentPrice,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

def charge (t : Plan n α) (m d k : ℕ) :=
  ((m+k+1:ℕ):ℝ)^d * t.delay k

lemma charge_nn (t : Plan n α) (m d k : ℕ) : 0 ≤ t.charge m d k :=
  mul_nonneg (by positivity) (delay_nn _ _)

lemma late_charge (t : Plan n α) (m d l : ℕ) :
    t.charge m d (l+t.threshold) ≤ ((m+t.threshold+1:ℕ):ℝ)^d * momentPrice d l := by
  have h : m+(l+t.threshold)+1 ≤ (m+t.threshold+1)*(l+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.le_mul_of_pos_left l (show 0 < m+t.threshold+1 by omega)
    omega
  have he : ((m+(l+t.threshold)+1:ℕ):ℝ) ≤ ((m+t.threshold+1:ℕ):ℝ)*((l:ℝ)+1) := by
    exact_mod_cast h
  rw [charge,momentPrice,←mul_assoc,←mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he d) (delay_tail t l)
    (delay_nn _ _) (by positivity)

lemma summable_charge (t : Plan n α) (m d : ℕ) : Summable (t.charge m d) := by
  apply (summable_nat_add_iff t.threshold).mp
  exact Summable.of_nonneg_of_le (fun l => charge_nn _ _ _ _) (late_charge t m d)
    ((summable_price d).mul_left _)

lemma early_charge (t : Plan n α) (m d : ℕ) :
    ∑ i ∈ Finset.range t.threshold, t.charge m d i ≤ ((m+t.threshold+1:ℕ):ℝ)^(d+1) := by
  let B : ℝ := ((m+t.threshold+1:ℕ):ℝ)
  have hn : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ _ ∈ Finset.range t.threshold, B^d := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := Finset.mem_range.mp hi
      have he : ((m+i+1:ℕ):ℝ) ≤ B := by unfold B; exact_mod_cast (show m+i+1 ≤ m+t.threshold+1 by omega)
      exact (mul_le_of_le_one_right (by positivity) (delay_one t i)).trans
        (pow_le_pow_left₀ (by positivity) he d)
    _ = (t.threshold:ℝ)*B^d := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_succ',show ((m+t.threshold+1:ℕ):ℝ) = B from rfl]
      exact mul_le_mul_of_nonneg_right
        (by unfold B; exact_mod_cast (show t.threshold ≤ m+t.threshold+1 by omega)) (by positivity)

def priceFactor (d : ℕ) := 1 + ∑' l, momentPrice d l

theorem expected_bound (t : Plan n α) (m d : ℕ) :
    ∑' k, t.charge m d k ≤ ((m+t.threshold+1:ℕ):ℝ)^(d+1)*priceFactor d := by
  let B : ℝ := ((m+t.threshold+1:ℕ):ℝ)
  have hb : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ m+t.threshold+1 by omega)
  have hh := summable_charge t m d
  rw [←hh.sum_add_tsum_nat_add t.threshold,priceFactor,mul_add,mul_one]
  refine add_le_add (early_charge t m d) ?_
  have hlate := (summable_nat_add_iff t.threshold).mpr hh
  have h := hlate.tsum_le_tsum (late_charge t m d) ((summable_price d).mul_left _)
  rw [(summable_price d).tsum_mul_left] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_succ d))
    (tsum_nonneg fun l => by unfold momentPrice; positivity)

end Plan
end
end Binary
end BasisSampling.Geometry.Exact

-- GridRefine
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

def child (i : Grid n b) (r : Grid n 2) : Grid n (b*2) :=
  fun j => finProdFinEquiv (i j, r j)

def refineGrid (n b : ℕ) : Grid n b × Grid n 2 ≃ Grid n (b*2) where
  toFun p := child p.1 p.2
  invFun x := (fun j => (finProdFinEquiv.symm (x j)).1, fun j => (finProdFinEquiv.symm (x j)).2)
  left_inv p := by simp [child]
  right_inv x := by funext j; exact finProdFinEquiv.apply_symm_apply (x j)

lemma child_digit (i : Grid n b) (r : Grid n 2) (j : Fin n) :
    (child i r j).val = (r j).val + 2*(i j).val := rfl

lemma child_box (i : Grid n b) (r : Grid n 2) : box (child i r) ⊆ box i := by
  intro x hx j
  have hh := hx j
  rw [child_digit] at hh
  have h : ((r j).val:ℝ) ≤ 1 := by exact_mod_cast (show (r j).val ≤ 1 by omega)
  have hn := Nat.cast_nonneg (α:=ℝ) (r j).val
  push_cast at hh
  constructor <;> linarith

lemma child_union (hb : 0 < b) (i : Grid n b) :
    (⋃ r, box (child i r)) = box i := by
  refine Set.Subset.antisymm (Set.iUnion_subset (child_box i)) ?_
  intro x hx
  have hu := box_inside hb i hx
  rw [←grid_partition (show 0 < b*2 by omega)] at hu
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
  obtain ⟨⟨z,r⟩,rfl⟩ := (refineGrid n b).surjective j
  change x ∈ box (child z r) at hj
  have he : z = i := by
    by_contra h
    exact Set.disjoint_left.mp (box_disjoint h) (child_box z r hj) hx
  subst z
  exact Set.mem_iUnion.mpr ⟨r,hj⟩

lemma children_disjoint (i : Grid n b) {r s : Grid n 2} (h : r ≠ s) :
    Disjoint (box (child i r)) (box (child i s)) := by
  apply box_disjoint
  intro he
  exact h (congrArg Prod.snd ((refineGrid n b).injective
    (show refineGrid n b (i,r) = refineGrid n b (i,s) from he)))

noncomputable section

def mean (f : Grid n b → ℝ) := (∑ i, f i) / (b:ℝ)^n
def nextMean (g : Grid n (b*2) → ℝ) (i : Grid n b) :=
  mean (fun r : Grid n 2 => g (child i r))

lemma mean_constant (hb : 0 < b) (a : ℝ) : mean (fun _ : Grid n b => a) = a := by
  simp only [mean,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow]
  exact mul_div_cancel_left₀ a (by positivity)

lemma mean_next (g : Grid n (b*2) → ℝ) : mean (nextMean g) = mean g := by
  have he : ∑ z : Grid n b × Grid n 2, g (child z.1 z.2) = ∑ i, g i :=
    Equiv.sum_comp (refineGrid n b) g
  rw [Fintype.sum_prod_type] at he
  change (∑ i : Grid n b, (∑ r : Grid n 2, g (child i r)) / ((2:ℕ):ℝ)^n) / (b:ℝ)^n = _
  rw [←Finset.sum_div,he,mean,Nat.cast_mul,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Binary
end BasisSampling.Geometry.Exact

-- LeafPayoff
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open scoped Classical
variable {α : Type} [Fintype α]

def cellMass (t : Plan n α) (a : α) (i : Grid n b) := vol (box i ∩ t.region a)
def payoff (t : Plan n α) (g : α → ℝ) (i : Grid n b) :=
  (b:ℝ)^n * ∑ a, t.cellMass a i * g a

omit [Fintype α] in
lemma mass_split (hb : 0 < b) (t : Plan n α) (a : α) (i : Grid n b) :
    t.cellMass a i = ∑ r : Grid n 2, t.cellMass a (child i r) := by
  let A (r : Grid n 2) := box (child i r) ∩ t.region a
  have hh : box i ∩ t.region a = ⋃ r, A r := by
    rw [←child_union hb i,Set.iUnion_inter]
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro r s h
    exact (children_disjoint i h).mono Set.inter_subset_left Set.inter_subset_left
  have hm (r) : MeasurableSet (A r) :=
    (box_measurable (show 0 < b*2 by omega) _).inter
      ((unit_measurable n).inter (t.answer_measurable a))
  have hs (r) : volume (A r) ≠ ⊤ :=
    unit_finite (Set.inter_subset_left.trans (box_inside (show 0 < b*2 by omega) _))
  rw [cellMass,hh]
  exact measureReal_iUnion_fintype hdis hm hs

lemma payoff_nn (t : Plan n α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) (i : Grid n b) :
    0 ≤ t.payoff g i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => mul_nonneg measureReal_nonneg (hg a))

lemma payoff_split (hb : 0 < b) (t : Plan n α) (g : α → ℝ) (i : Grid n b) :
    t.payoff g i = nextMean (fun j => t.payoff g j) i := by
  have he : (∑ a, t.cellMass a i * g a) =
      ∑ r : Grid n 2, ∑ a, t.cellMass a (child i r) * g a := by
    rw [Finset.sum_comm (s := Finset.univ (α := Grid n 2))]
    apply Finset.sum_congr rfl
    intro a _
    rw [mass_split hb t a i,Finset.sum_mul]
  simp only [payoff,nextMean,mean,←Finset.mul_sum,he,Nat.cast_mul,mul_pow]
  field_simp

lemma payoff_done (hb : 0 < b) (t : Plan n α) (g : α → ℝ) (i : Grid n b) (a : α)
    (ha : t.probe i = some a) : t.payoff g i = g a := by
  have hf : box i ⊆ t.region a :=
    fun x hx => ⟨box_inside hb i hx,t.probe_correct hb i ha hx⟩
  have hh (z : α) (hz : z ≠ a) : box i ∩ t.region z = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact hz (Eq.trans (show t.answer x = z from hx.2.2).symm (t.probe_correct hb i ha hx.1))
  rw [payoff,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [cellMass,Set.inter_eq_left.mpr hf,box_volume hb]
    field_simp
  · intro z _ hz
    simp [cellMass,hh z hz,vol]

def start (n : ℕ) : Grid n 1 := fun _ => 0
lemma start_eq (n : ℕ) : box (start n) = unit n := by
  rw [box_eq (by decide)]
  simp [unit,start]

lemma payoff_start (t : Plan n α) (g : α → ℝ) :
    t.payoff g (start n) = ∑ a, t.chance a * g a := by
  simp [payoff,cellMass,start_eq,chance,region,←Set.inter_assoc]

end Plan
end
end Binary
end BasisSampling.Geometry.Exact

-- ConditionalCost
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open scoped Classical
variable {α : Type} {k : ℕ}

abbrev Prefix (n k : ℕ) := Grid n (2^k)
def stagePrice (m d k : ℕ) := ((m+k+1:ℕ):ℝ)^d

def later (t : Plan n α) (m d : ℕ) : (l k : ℕ) → Prefix n k → ℝ
  | 0,k,i => if t.probe i = none then stagePrice m d k else 0
  | l+1,k,i => nextMean (t.later m d l (k+1)) i

lemma later_nn (t : Plan n α) (m d l : ℕ) (i : Prefix n k) :
    0 ≤ t.later m d l k i := by
  induction l generalizing k with
  | zero =>
    rw [later]
    split
    · unfold stagePrice; positivity
    · exact le_rfl
  | succ l ih =>
    rw [later]
    change 0 ≤ (∑ r : Grid n 2, t.later m d l (k+1) (child i r)) / ((2:ℕ):ℝ)^n
    exact div_nonneg (Finset.sum_nonneg fun r _ => ih (k:=k+1) (child i r)) (by positivity)

lemma later_mean (t : Plan n α) (m d l k : ℕ) :
    mean (t.later m d l k) = t.charge m d (l+k) := by
  induction l generalizing k with
  | zero =>
    rw [zero_add]
    have he : t.later m d 0 k = fun i : Prefix n k =>
        if t.probe i = none then stagePrice m d k else 0 := by funext i; rw [later]
    rw [he,mean,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,charge,delay,pending,stagePrice]
    ring
  | succ l ih =>
    have he : t.later m d (l+1) k = nextMean (b:=2^k) (t.later m d l (k+1)) := by
      funext i; rw [later]
    rw [he]
    have hn := mean_next (n:=n) (b:=2^k) (t.later m d l (k+1))
    exact hn.trans ((ih (k+1)).trans (by rw [show l+(k+1) = l+1+k by omega]))

lemma later_le (t : Plan n α) (m d l : ℕ) (i : Prefix n k) :
    t.later m d l k i ≤ ((2^k:ℕ):ℝ)^n * t.charge m d (l+k) := by
  rw [←later_mean t m d l k,mean,mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f:=t.later m d l k) (fun j _ => later_nn t m d l j)
    (Finset.mem_univ _)

lemma later_summable (t : Plan n α) (m d : ℕ) (i : Prefix n k) :
    Summable fun l => t.later m d l k i :=
  Summable.of_nonneg_of_le (fun _ => later_nn _ _ _ _ _) (fun _ => later_le _ _ _ _ _)
    (((summable_nat_add_iff k).mpr (summable_charge t m d)).mul_left _)

def future (t : Plan n α) (m d k : ℕ) (i : Prefix n k) := ∑' l, t.later m d l k i

lemma future_nn (t : Plan n α) (m d : ℕ) (i : Prefix n k) :
    0 ≤ t.future m d k i :=
  tsum_nonneg fun l => later_nn t m d l i

end Plan
end
end Binary
end BasisSampling.Geometry.Exact

-- ExpectedAccount
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open scoped Classical
variable {α : Type} {k : ℕ}

lemma future_split (t : Plan n α) (m d : ℕ) (i : Prefix n k) (h : t.probe i = none) :
    t.future m d k i = stagePrice m d k + nextMean (b:=2^k) (t.future m d (k+1)) i := by
  rw [future,(later_summable t m d i).tsum_eq_zero_add,later,if_pos h]
  congr 1
  let f (r : Grid n 2) (l : ℕ) := t.later m d l (k+1) (child i r)
  have he (l) : t.later m d (l+1) k i = (∑ r, f r l)/((2:ℕ):ℝ)^n := by
    rw [later]
    rfl
  have hs : ∀ r ∈ Finset.univ, Summable (f r) :=
    fun r _ => later_summable t m d (k:=k+1) (child i r)
  simp_rw [he]
  rw [tsum_div_const,Summable.tsum_finsetSum hs]
  rfl

lemma future_initial (t : Plan n α) (m d : ℕ) :
    t.future m d 0 (start n) ≤ ((m+t.threshold+1:ℕ):ℝ)^(d+1) * priceFactor d := by
  refine le_trans ?_ (expected_bound t m d)
  apply (later_summable t m d (k:=0) (start n)).tsum_le_tsum _ (summable_charge t m d)
  intro l
  have hh := later_le t m d l (k:=0) (start n)
  simpa using hh

lemma mean_add (f g : Grid n b → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean,Finset.sum_add_distrib,add_div]

lemma mean_times (c : ℝ) (g : Grid n b → ℝ) :
    mean (fun i => c * g i) = c * mean g := by
  simp only [mean,←Finset.mul_sum,mul_div_assoc]

lemma mean_plus (hb : 0 < b) (c : ℝ) (g : Grid n b → ℝ) :
    mean (fun i => c + g i) = c + mean g :=
  (mean_add (fun _ => c) g).trans (congrArg (· + mean g) (mean_constant hb _))

variable [Fintype α]
def account (t : Plan n α) (m d : ℕ) (a : ℝ) (g : α → ℝ) (k : ℕ) (i : Prefix n k) :=
  a * t.future m d k i + t.payoff g i

lemma account_split (t : Plan n α) (m d : ℕ) (a : ℝ) (g : α → ℝ) (i : Prefix n k)
    (h : t.probe i = none) :
    t.account m d a g k i =
    a*stagePrice m d k + mean (fun r : Grid n 2 => t.account m d a g (k+1) (child i r)) := by
  rw [account,future_split _ _ _ _ h,payoff_split (Nat.two_pow_pos k)]
  unfold account
  rw [mean_add,mean_times,mul_add,add_assoc]
  rfl

lemma account_done (t : Plan n α) (m d : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (g : α → ℝ) (i : Prefix n k) (w : α) (h : t.probe i = some w) :
    g w ≤ t.account m d a g k i := by
  rw [account,payoff_done (Nat.two_pow_pos k) _ _ _ w h]
  exact le_add_of_nonneg_left (mul_nonneg ha (future_nn t m d i))

end Plan
end
end Binary
end BasisSampling.Geometry.Exact

-- GridRoll
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
variable {n k : ℕ} {α Q R : Type} {z : Test} {O : Oracle} {P : Block 3 Q} {U : Block 3 R}

abbrev Digits (n : ℕ) := Fin (2^n) ≃ Grid n 2
def coded (e : Digits n) (f : Grid n 2 → ℝ) (i : ℕ) :=
  if h : i < 2^n then f (e ⟨i,h⟩) else 0
def rollCost (n : ℕ) := 2*(2*(n:ℝ)+1)

lemma coded_price (z : Test) (e : Digits n) (f : Grid n 2 → ℝ) :
    price z n (coded e f) = rollCost n * fee z + mean f := by
  have he : ∑ i ∈ range (2^n), coded e f i = ∑ r, f r := by
    rw [←Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ (Equiv.sum_comp e f)
    exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt
  simp only [price,rollCost,mean,Nat.cast_ofNat,he]

lemma roll_grid (e : Digits n) (y : Bits) (v : Bool) (C : Entry 3)
    (f : Grid n 2 → ℝ) (hf : ∀ r, 0 ≤ f r)
    (h : ∀ j : Fin (2^n),
      Flow P O z (point (state y v 0 (word n j.val [])) (f (e j))) C) :
    Flow (seqBlock roll P) O z (point (state y v n []) (rollCost n * fee z + mean f)) C := by
  let T : Entry 3 := fun a c => Flow P O z (point a c) C
  have hv : accept T y v n [] (coded e f) := by
    intro i hi
    rw [coded,dif_pos hi]
    exact ⟨hf _,h ⟨i,hi⟩⟩
  have hp : Flow P O z T C := Flow.collect fun _ _ h => h
  rw [←coded_price z e f]
  exact (roll_rule hv).seq hp

structure Layout (n : ℕ) where
  digits : Digits n
  payload : ∀ k, Prefix n k → Bits
  reply : ∀ k, Prefix n k → Bool

def Layout.live (L : Layout n) (i : Prefix n k) : Store 3 :=
  state (L.payload k i) (L.reply k i) n []
def Layout.read (L : Layout n) (i : Prefix n k) (j : Fin (2^n)) : Store 3 :=
  state (L.payload k i) (L.reply k i) 0 (word n j.val [])

def Ended (t : Plan n α) (L : Layout n) (out : α → Store 3 → Prop)
    (k : ℕ) (i : Prefix n k) (u : Store 3) : Prop :=
  match t.probe i with
  | none => u = L.live i
  | some a => u.regs 3 = [] ∧ out a u

def Refinement (P : Block 3 Q) (O : Oracle) (t : Plan n α) (L : Layout n)
    (out : α → Store 3 → Prop) (m d : ℕ) (a : ℝ) :=
  ∀ k (i : Prefix n k), t.probe i = none → ∀ j : Fin (2^n),
  ∃ (u : Store 3) (s : ℕ), Exec P O (L.read i j) u s ∧
    Ended t L out (k+1) (child i (L.digits j)) u ∧
    rollCost n + 2*s + 2 ≤ a*stagePrice m d k

end Stream
end
end BasisSampling.Program

-- GridRefresh
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
variable {n k : ℕ} {α Q R : Type} {z : Test} {O : Oracle} {P : Block 3 Q} {U : Block 3 R}
variable [Fintype α] {m d : ℕ} {a : ℝ} {t : Plan n α} {L : Layout n}
    {out : α → Store 3 → Prop} {g : α → ℝ} {C : Entry 3}

def atTest (t : Plan n α) (L : Layout n) (z : Test) (m d : ℕ) (a : ℝ)
    (g : α → ℝ) : Entry 3 := fun u c =>
  ∃ (k : ℕ) (i : Prefix n k), t.probe i = none ∧ u = L.live i ∧
    c = t.account m d (a*fee z) g k i

def waitTest (t : Plan n α) (L : Layout n) (z : Test) (m d : ℕ) (a : ℝ)
    (g : α → ℝ) (C : Entry 3) : Entry 3 := fun u c =>
  (∃ h, atTest t L z m d a g u h ∧ c = 2*fee z+h) ∨ result z C u c

lemma balance_nn (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w) (i : Prefix n k) :
    0 ≤ t.account m d (a*fee z) g k i :=
  add_nonneg (mul_nonneg (mul_nonneg ha (fee_nonneg z)) (t.future_nn m d i))
    (t.payoff_nn g hg i)

lemma close_prefix (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w u, out w u → C u (g w)) {u : Store 3} {i : Prefix n k}
    (hu : Ended t L out k i u) :
    ∃ c, waitTest t L z m d a g C u c ∧ 0 ≤ c ∧
      c ≤ 2*fee z + t.account m d (a*fee z) g k i := by
  have hf := fee_nonneg z
  unfold Ended at hu
  cases h : t.probe i with
  | none =>
    rw [h] at hu
    exact ⟨_,Or.inl ⟨_,⟨k,i,h,hu,rfl⟩,rfl⟩,
      add_nonneg (by positivity) (balance_nn ha hg i),le_rfl⟩
  | some w =>
    rw [h] at hu
    exact ⟨_,Or.inr ⟨hu.1,g w,hc w u hu.2,hg w,rfl⟩,
      add_nonneg (by positivity) (hg w),
      add_le_add_right (t.account_done m d (mul_nonneg ha hf) g i w h) _⟩

lemma refresh (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w u, out w u → C u (g w))
    (h : Refinement P O t L out m d a) :
    Flow (seqBlock roll P) O z (atTest t L z m d a g) (waitTest t L z m d a g C) := by
  apply Flow.collect
  rintro _ _ ⟨k,i,hi,rfl,rfl⟩
  let W := waitTest t L z m d a g C
  let next (r : Grid n 2) := t.account m d (a*fee z) g (k+1) (child i r)
  let F (r : Grid n 2) := (a*stagePrice m d k - rollCost n)*fee z + next r
  have hf := fee_nonneg z
  have hroom : 0 ≤ a*stagePrice m d k - rollCost n := by
    obtain ⟨_,s,_,_,hs⟩ := h k i hi ⟨0,Nat.two_pow_pos _⟩
    linarith
  have hF (r) : 0 ≤ F r := add_nonneg (mul_nonneg hroom hf)
    (balance_nn ha hg (k:=k+1) (child i r))
  have he (j : Fin (2^n)) : Flow P O z (point (L.read i j) (F (L.digits j))) W := by
    obtain ⟨u,s,hP,hu,hs⟩ := h k i hi j
    obtain ⟨c,hc',hn,hb⟩ := close_prefix (m:=m) (d:=d) (z:=z) ha hg hc hu
    apply (hP.post hn hc').increase
    unfold F next
    linarith only [hb,mul_le_mul_of_nonneg_right hs hf]
  have hr := roll_grid L.digits (L.payload k i) (L.reply k i) W F hF he
  refine hr.increase ?_
  rw [t.account_split m d _ _ i hi,show mean F =
    (a*stagePrice m d k - rollCost n)*fee z + mean next from mean_plus (by decide) _ _]
  unfold next
  apply le_of_eq
  ring

end Stream
end
end BasisSampling.Program

-- TreeSample
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
variable {n k : ℕ} {α Q R : Type} {z : Test} {O : Oracle} {P : Block 3 Q} {U : Block 3 R}
variable [Fintype α] {m d : ℕ} {a : ℝ} {t : Plan n α} {L : Layout n}
    {out : α → Store 3 → Prop} {g : α → ℝ} {C : Entry 3}

lemma repeat_grid (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w u, out w u → C u (g w))
    (h : Refinement P O t L out m d a) :
    Flow (reject P) O z (waitTest t L z m d a g C) C := by
  apply loop_rule (refresh ha hg hc h)
  rintro _ _ (⟨v,⟨k,i,hi,rfl,rfl⟩,rfl⟩|⟨hm,u,hu,hu',rfl⟩)
  · have hn := fee_nonneg z
    have hh := balance_nn (t:=t) (m:=m) (d:=d) (z:=z) ha hg i
    refine ⟨by positivity,fun _ => t.account m d (a*fee z) g k i,?_,by linarith⟩
    exact fun _ => ⟨k,i,hi,rfl,rfl⟩
  · have hn := fee_nonneg z
    refine ⟨by positivity,fun _ => u,?_,by linarith⟩
    intro b
    simpa [nonempty,view,hm] using hu

def priceTree (t : Plan n α) (m d s : ℕ) (a : ℝ) :=
  2*(s:ℝ) + 2 + a*(((m+t.threshold+1:ℕ):ℝ)^(d+1)*priceFactor d)

theorem sample_tree {u v : Store 3} {s : ℕ} (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w y, out w y → C y (g w))
    (hu : Exec U O u v s) (hv : Ended t L out 0 (start n) v)
    (h : Refinement P O t L out m d a) :
    Flow (sample U P) O z
      (point u (priceTree t m d s a * fee z + ∑ w, t.chance w * g w)) C := by
  obtain ⟨c,hc',hn,hb⟩ := close_prefix (m:=m) (d:=d) (z:=z) ha hg hc hv
  have he := hu.post (z:=z) (B:=waitTest t L z m d a g C) hn hc'
  apply (he.seq (repeat_grid ha hg hc h)).increase
  have hp := mul_le_mul_of_nonneg_left (t.future_initial m d) (mul_nonneg ha (fee_nonneg z))
  rw [Plan.account,t.payoff_start] at hb
  unfold priceTree
  linarith only [hb,hp]

end Stream
end
end BasisSampling.Program

-- Spacings
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

def standard (n : ℕ) : Set (Vec n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
def closed (n : ℕ) : Set (Vec n) := Set.Icc 0 1
def ordered (n : ℕ) : Set (Vec n) := {x | x ∈ closed n ∧ Monotone x}
def initialSums (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

lemma det_initialSums (n : ℕ) : (initialSums n).det = 1 := by
  apply Eq.trans (Matrix.det_of_isLowerTriangular _ ?_)
  · simp [initialSums]
  · intro i j h
    exact if_neg (not_le_of_gt h)

lemma initialSums_sum (x : Vec n) (i : Fin n) :
    (initialSums n).mulVec x i = ∑ j ∈ Finset.Iic i, x j := by
  have he : Finset.Iic i = Finset.univ.filter (fun j => j ≤ i) := by ext; simp
  rw [he,Finset.sum_filter]
  simp [initialSums,Matrix.mulVec,dotProduct,ite_mul]

lemma initialSums_map (x : Vec n) (h : x ∈ standard n) :
    (initialSums n).mulVec x ∈ ordered n := by
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun i j hij => ?_⟩
  · rw [initialSums_sum]
    exact Finset.sum_nonneg fun j _ => h.1 j
  · rw [initialSums_sum]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => h.1 j)) h.2
  · rw [initialSums_sum,initialSums_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij) (fun j _ _ => h.1 j)

lemma previous_le (x : Vec n) (h : (initialSums n).mulVec x ∈ ordered n) (i : Fin n) :
    ∑ j ∈ Finset.Iio i, x j ≤ (initialSums n).mulVec x i := by
  rcases (Finset.Iio i).eq_empty_or_nonempty with he|hn
  · rw [he,Finset.sum_empty]
    exact h.1.1 i
  · let a := (Finset.Iio i).max' hn
    have ha : a < i := Finset.mem_Iio.mp (Finset.max'_mem _ _)
    have he : Finset.Iio i = Finset.Iic a := by
      ext j
      exact ⟨fun hj => Finset.mem_Iic.mpr (Finset.le_max' _ _ hj),
        fun hj => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hj).trans_lt ha)⟩
    rw [he,←initialSums_sum]
    exact h.2 ha.le

lemma initialSums_iff (x : Vec n) : (initialSums n).mulVec x ∈ ordered n ↔ x ∈ standard n := by
  refine ⟨fun h => ⟨?_,?_⟩,initialSums_map x⟩
  · intro i
    have hh := previous_le x h i
    rw [initialSums_sum,←Finset.sum_Iio_add_eq_sum_Iic] at hh
    exact (le_add_iff_nonneg_right _).mp hh
  · rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he|hn
    · simp [he]
    · let j := Finset.univ.max' hn
      have hh := h.1.2 j
      have hu : Finset.Iic j = Finset.univ := Finset.eq_univ_of_forall (fun i =>
        Finset.mem_Iic.mpr (Finset.le_max' _ _ (Finset.mem_univ _)))
      rw [initialSums_sum,hu] at hh
      exact hh

def gaps (y : Vec n) := (initialSums n)⁻¹.mulVec y

lemma recover (y : Vec n) : (initialSums n).mulVec (gaps y) = y := by
  rw [gaps,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
    (by rw [det_initialSums]; exact isUnit_one),Matrix.one_mulVec]

lemma recover' (x : Vec n) : gaps ((initialSums n).mulVec x) = x := by
  rw [gaps,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (by rw [det_initialSums]; exact isUnit_one),Matrix.one_mulVec]

end
end Spacings
end BasisSampling.Geometry.Exact

-- SortVolume
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

def arrange (x : Vec n) := x ∘ Tuple.sort x

lemma sorted_set (s : Set (Vec n)) :
    arrange ⁻¹' s = ⋃ p : Equiv.Perm (Fin n), {x | Monotone (x ∘ p) ∧ x ∘ p ∈ s} := by
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.mpr ⟨Tuple.sort x,Tuple.monotone_sort x,hx⟩
  · intro hx
    obtain ⟨p,hp,hs⟩ := Set.mem_iUnion.mp hx
    rw [Tuple.comp_sort_eq_comp_iff_monotone.mpr hp] at hs
    exact hs

lemma monotone_set (p : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Vec n | Monotone (x ∘ p)} := by
  have he : {x : Vec n | Monotone (x ∘ p)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x (p i) ≤ x (p j)} := by
    ext x; simp [Monotone]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (isClosed_le (show Continuous fun x : Vec n => x (p i) from continuous_apply _) (show Continuous fun x : Vec n => x (p j) from continuous_apply _)).measurableSet

lemma shuffle (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Vec n => x ∘ p) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) p).symm

lemma arrange_measurable : Measurable (arrange (n:=n)) := by
  intro s hs
  rw [sorted_set]
  exact MeasurableSet.iUnion fun p => (monotone_set p).inter (hs.preimage (shuffle p).measurable)

lemma ordered_measurable (n : ℕ) : MeasurableSet (ordered n) := by
  exact measurableSet_Icc.inter (monotone_set (Equiv.refl _))

lemma closed_perm (x : Vec n) (p : Equiv.Perm (Fin n)) :
    x ∘ p ∈ closed n ↔ x ∈ closed n := by
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨fun i => by simpa using (show 0 ≤ x (p (p.symm i)) from hl (p.symm i)),
      fun i => by simpa using (show x (p (p.symm i)) ≤ 1 from hu (p.symm i))⟩
  · exact fun h => ⟨fun i => h.1 (p i),fun i => h.2 (p i)⟩

def sector (s : Set (Vec n)) (p : Equiv.Perm (Fin n)) :=
  (fun x : Vec n => x ∘ p) ⁻¹' (ordered n ∩ s)

lemma sectors (s : Set (Vec n)) :
    closed n ∩ (arrange ⁻¹' s) = ⋃ p, sector s p := by
  rw [sorted_set,Set.inter_iUnion]
  apply Set.iUnion_congr
  intro p
  ext x
  simp only [sector,Set.mem_preimage,Set.mem_inter_iff,ordered,Set.mem_ofPred_eq,
    closed_perm,and_assoc]

lemma separate (s : Set (Vec n)) {p q : Equiv.Perm (Fin n)} (hp : p ≠ q) :
    AEDisjoint volume (sector s p) (sector s q) := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hp (Equiv.ext h)
  have he : (fun x : Vec n => x (p i)) ≠ (fun x : Vec n => x (q i)) := by
    intro h
    have hh := congrFun h (fun j => if p i = j then 1 else 0)
    simp [hi] at hh
  have ht := Aff.no_tie (.proj _) (.proj _) he
  rw [ae_iff] at ht
  apply measure_mono_null _ ht
  intro x hx hn
  have hh : x ∘ p = x ∘ q := Tuple.unique_monotone hx.1.1.2 hx.2.1.2
  exact hn (congrFun hh i)

theorem sorted_volume {s : Set (Vec n)} (hs : MeasurableSet s) :
    volume (closed n ∩ (arrange ⁻¹' s)) =
      (Fintype.card (Equiv.Perm (Fin n)):ENNReal) * volume (ordered n ∩ s) := by
  have hm := (ordered_measurable n).inter hs
  rw [sectors,measure_iUnion₀ (fun _ _ h => separate s h)
    (fun p => (hm.preimage (shuffle p).measurable).nullMeasurableSet),tsum_fintype]
  have h (p) : volume (sector s p) = volume (ordered n ∩ s) :=
    (shuffle p).measure_preimage hm.nullMeasurableSet
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end Spacings
end BasisSampling.Geometry.Exact

-- SpacingLaw
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

lemma closed_volume (n : ℕ) : volume (closed n) = 1 := by
  rw [closed,←Set.pi_univ_Icc,volume_pi_pi]
  simp [Real.volume_Icc]

lemma ae_closed (n : ℕ) : Binary.unit n =ᵐ[volume] closed n := by
  apply ae_eq_of_subset_of_measure_ge _ _ (Binary.unit_measurable n).nullMeasurableSet
  · rw [closed_volume]
    exact ENNReal.one_ne_top
  · exact fun _ h => ⟨fun i => (h i trivial).1,fun i => (h i trivial).2.le⟩
  · rw [Binary.unit_measure,closed_volume]

def sample (x : Vec n) := gaps (arrange x)

lemma gaps_measurable : Measurable (gaps (n:=n)) :=
  (Matrix.toLin' (initialSums n)⁻¹).continuous_of_finiteDimensional.measurable

lemma sample_measurable : Measurable (sample (n:=n)) :=
  gaps_measurable.comp arrange_measurable

lemma pull_gaps (s : Set (Vec n)) : ordered n ∩ (gaps ⁻¹' s) =
    (initialSums n).mulVec '' (standard n ∩ s) := by
  ext x
  constructor
  · intro hx
    refine ⟨gaps x,⟨?_,hx.2⟩,recover x⟩
    rw [←initialSums_iff,recover]
    exact hx.1
  · rintro ⟨y,⟨hy,hs⟩,rfl⟩
    exact ⟨initialSums_map y hy,show gaps _ ∈ s by rwa [recover']⟩

lemma push_sums (s : Set (Vec n)) :
    volume ((initialSums n).mulVec '' s) = volume s := by
  have he := Measure.addHaar_image_linearMap volume (Matrix.toLin' (initialSums n)) s
  rw [LinearMap.det_toLin',det_initialSums,abs_one,ENNReal.ofReal_one,one_mul] at he
  exact he

theorem sample_volume {s : Set (Vec n)} (hs : MeasurableSet s) :
    volume (Binary.unit n ∩ (sample ⁻¹' s)) =
      (Fintype.card (Equiv.Perm (Fin n)):ENNReal) * volume (standard n ∩ s) := by
  calc
    _ = volume (closed n ∩ (arrange ⁻¹' (gaps ⁻¹' s))) := by
      apply measure_congr
      filter_upwards [ae_closed n] with x hx
      exact propext (and_congr (iff_of_eq hx) Iff.rfl)
    _ = _ := by rw [sorted_volume (hs.preimage gaps_measurable),pull_gaps,push_sums]

theorem normalization (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)):ENNReal) = (volume (standard n))⁻¹ := by
  apply ENNReal.eq_inv_of_mul_eq_one_left
  simpa only [Set.preimage_univ,Set.inter_univ,Binary.unit_measure] using
    (sample_volume (n:=n) MeasurableSet.univ).symm

def uniform {X : Type} [MeasureSpace X] (s : Set X) : Measure X :=
  (volume s)⁻¹ • volume.restrict s

lemma uniform_apply {X : Type} [MeasureSpace X] {t : Set X} (s : Set X)
    (ht : MeasurableSet t) : uniform s t = (volume s)⁻¹ * volume (s ∩ t) := by
  rw [uniform,Measure.smul_apply,Measure.restrict_apply ht,Set.inter_comm,smul_eq_mul]

theorem sample_uniform (n : ℕ) :
    MeasurePreserving sample (volume.restrict (Binary.unit n)) (uniform (standard n)) := by
  refine ⟨sample_measurable,?_⟩
  ext s hs
  rw [Measure.map_apply sample_measurable hs,Measure.restrict_apply (hs.preimage sample_measurable),
    Set.inter_comm,sample_volume hs,normalization,uniform_apply _ hs]

end
end Spacings
end BasisSampling.Geometry.Exact

-- UniformImage
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

lemma uniform_preimage {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    {f : X → Y} (h : MeasurePreserving f volume volume) {A : Set Y}
    (ha : MeasurableSet A) :
    MeasurePreserving f (uniform (f ⁻¹' A)) (uniform A) := by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,uniform_apply _ (hs.preimage h.measurable),
    uniform_apply _ hs,←Set.preimage_inter,h.measure_preimage ha.nullMeasurableSet,
    h.measure_preimage (ha.inter hs).nullMeasurableSet]

lemma uniform_image {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    {f : X → Y} (h : Measurable f) {c : ENNReal}
    (hz : c ≠ 0) (ht : c ≠ ⊤)
    (hv : ∀ s : Set X, volume (f '' s) = c * volume s) (A : Set X) :
    MeasurePreserving f (uniform A) (uniform (f '' A)) := by
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs,uniform_apply _ (hs.preimage h),uniform_apply _ hs,
    ←Set.image_inter_preimage,hv,hv,ENNReal.mul_inv (.inl hz) (.inl ht)]
  calc
    _ = (c⁻¹*c) * ((volume A)⁻¹ * volume (A ∩ f ⁻¹' s)) := by
      rw [ENNReal.inv_mul_cancel hz ht,one_mul]
    _ = _ := by ac_rfl

variable {ι : Type} [Fintype ι]

lemma matrix_uniform [DecidableEq ι] (M : Matrix ι ι ℝ) (hm : M.det ≠ 0)
    (A : Set (Space ι)) : MeasurePreserving M.mulVec (uniform A) (uniform (M.mulVec '' A)) := by
  refine uniform_image (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hm)).ne' ENNReal.ofReal_ne_top ?_ A
  intro s
  rw [←LinearMap.det_toLin']
  exact Measure.addHaar_image_linearMap volume (Matrix.toLin' M) s

lemma renumber_uniform (e : ι ≃ Fin n) {A : Set (Space ι)} (ha : MeasurableSet A) :
    MeasurePreserving (fun x : Vec n => x ∘ e)
      (uniform ((fun x : Vec n => x ∘ e) ⁻¹' A)) (uniform A) :=
  uniform_preimage (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm ha

end
end Spacings
end BasisSampling.Geometry.Exact

-- TileSample
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open MeasureTheory
variable {V : Square I p r}

def scatter (e : Axis I p r ≃ Fin d) (x : Vec d) : Vector I p r :=
  Spacings.sample x ∘ e

lemma scatter_uniform (e : Axis I p r ≃ Fin d) :
    MeasurePreserving (scatter e) (volume.restrict (Binary.unit d))
      (Spacings.uniform (simplex I p r)) := by
  have he : (fun x : Vec d => x ∘ e) ⁻¹' simplex I p r = Spacings.standard d := by
    ext x
    change ((∀ i, 0 ≤ x (e i)) ∧ ∑ i, x (e i) ≤ 1) ↔ _
    rw [Equiv.sum_comp e]
    exact and_congr (e.surjective.forall (p:=fun j => 0 ≤ x j)).symm Iff.rfl
  have h := Spacings.renumber_uniform e (compact_simplex I p r).measurableSet
  rw [he] at h
  exact h.comp (Spacings.sample_uniform d)

def place (τ : Admissible I p r) (V : Square I p r) (σ : Admissible I p r)
    (e : Axis I p r ≃ Fin d) (x : Vec d) :=
  V⁻¹.mulVec ((cellMap σ τ).mulVec (scatter e x))

theorem place_uniform (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ σ : Admissible I p r) (hn : V.det ≠ 0) (e : Axis I p r ≃ Fin d) :
    MeasurePreserving (place τ V σ e) (volume.restrict (Binary.unit d))
      (Spacings.uniform (tiles τ V σ)) := by
  have hc : (cellMap σ τ).det ≠ 0 :=
    abs_pos.mp ((jacobian hm hp hr σ τ).symm ▸ weight_pos hm hp hr σ.property)
  have hi : V⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hn
  rw [tiles,preimage_eq hn,cell_image hm hp hr]
  exact (Spacings.matrix_uniform _ hi _).comp
    ((Spacings.matrix_uniform _ hc _).comp (scatter_uniform e))

end Polar
end
end BasisSampling.Program

-- CubeSample
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]

def shift (c : Space ι) (r : ℝ) (u : Space ι) : Space ι :=
  fun i => 2*r*u i + (c i - r)

omit [Fintype ι] in
lemma shift_image (c : Space ι) {r : ℝ} (hr : 0 < r) :
    shift c r '' Set.Icc (0 : Space ι) 1 = cube c r 0 := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    constructor <;> intro i <;> simp only [shift,Pi.zero_apply]
    · have h : 0 ≤ u i := hu.1 i
      nlinarith
    · have h : u i ≤ 1 := hu.2 i
      nlinarith
  · intro hx
    refine ⟨fun i => (x i - (c i - r))/(2*r),⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · have h : 0 + c i - r ≤ x i := hx.1 i
      exact div_nonneg (by linarith) (by positivity)
    · have h : x i ≤ 0 + c i + r := hx.2 i
      exact (div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by simp only [Pi.one_apply]; linarith)
    · ext i
      simp only [shift]
      field_simp
      ring

lemma shift_volume (c : Space ι) {r : ℝ} (hr : 0 < r) (s : Set (Space ι)) :
    volume (shift c r '' s) =
      ENNReal.ofReal ((2*r)^Module.finrank ℝ (Space ι)) * volume s := by
  let t : Space ι := fun i => c i - r
  have he : shift c r '' s =
      (fun x : Space ι => x + (-t)) ⁻¹' shrink (2*r) s := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,(add_neg_cancel_right ((2*r) • u) t).symm⟩
    · rintro ⟨u,hu,h⟩
      change (2*r) • u = x + (-t) at h
      exact ⟨u,hu,show (2*r) • u + t = x by rw [h,neg_add_cancel_right]⟩
  rw [he,measure_preimage_add_right]
  exact Measure.addHaar_smul_of_nonneg volume (by positivity) s

def move (e : ι ≃ Fin n) (c : Space ι) (r : ℝ) (u : Vec n) :=
  shift c r (u ∘ e)

lemma lift_cube (e : ι ≃ Fin n) :
    MeasurePreserving (fun u : Vec n => u ∘ e)
      (volume.restrict (Binary.unit n)) (uniform (Set.Icc (0 : Space ι) 1)) := by
  have he : (fun u : Vec n => u ∘ e) ⁻¹' Set.Icc (0 : Space ι) 1 = closed n := by
    ext x
    exact and_congr (e.surjective.forall (p:=fun j => 0 ≤ x j)).symm
      (e.surjective.forall (p:=fun j => x j ≤ 1)).symm
  have h := renumber_uniform (A:=Set.Icc (0 : Space ι) 1) e measurableSet_Icc
  have hm : uniform (closed n) = volume.restrict (Binary.unit n) := by
    rw [uniform,closed_volume,inv_one,one_smul,Measure.restrict_congr_set (ae_closed n)]
  rw [he,hm] at h
  exact h

theorem move_uniform (e : ι ≃ Fin n) (c : Space ι) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (move e c r) (volume.restrict (Binary.unit n)) (uniform (cube c r 0)) := by
  rw [←shift_image c hr]
  have h : Continuous (shift c r) := by unfold shift; fun_prop
  exact (uniform_image h.measurable (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top (shift_volume c hr) _).comp (lift_cube e)

end
end Spacings
end BasisSampling.Geometry.Exact

-- EndpointLaw
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {A B : Set (Space ι)} {r : ℝ} {c : Space ι}

omit [Fintype ι] in
lemma add_cube (x y c : Space ι) (r : ℝ) :
    x + y ∈ cube c r x ↔ y ∈ cube c r 0 := by
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> intro i <;>
    have h := hl i <;> have h' := hu i <;> dsimp at h h' ⊢ <;> linarith

def endpoint (z : Space ι × Space ι) := z.1 + z.2

lemma endpoint_volume (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    (productVolume ι) ((endpoint ⁻¹' B) ∩ (A ×ˢ cube c r 0)) =
    (productVolume ι) (pairs A B c r) := by
  have he : (endpoint ⁻¹' B) ∩ (A ×ˢ cube c r 0) =
      (fun z : Space ι × Space ι => (z.1,z.1+z.2)) ⁻¹' pairs A B c r := by
    ext z
    change z.1 + z.2 ∈ B ∧ z.1 ∈ A ∧ z.2 ∈ cube c r 0 ↔
      (z.1 ∈ A ∧ z.1 + z.2 ∈ B) ∧ z.1 + z.2 ∈ cube c r z.1
    rw [add_cube]
    tauto
  rw [he]
  exact (measurePreserving_prod_add volume volume).measure_preimage
    (pairs_compact ha hb c r).measurableSet.nullMeasurableSet

theorem endpoint_probability (ha : IsCompact A) (hb : IsCompact B)
    (c : Space ι) (hr : 0 < r) :
    ((uniform A).prod (uniform (cube c r 0))).real (endpoint ⁻¹' B) =
      transfer A B c r / (vol A * cubeVol ι r) := by
  have hm : Measurable (endpoint (ι:=ι)) := by unfold endpoint; fun_prop
  rw [measureReal_def,uniform,uniform,Measure.prod_smul_right,
    Measure.prod_smul_left,Measure.prod_restrict,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hb.measurableSet.preimage hm),endpoint_volume ha hb,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_inv,←measureReal_def,←measureReal_def,←measureReal_def,←vol,←vol,
    cube_size _ hr.le]
  rw [transfer,div_eq_mul_inv,mul_inv]
  ring

def destination (f g : Vec n → Space ι) (z : Vec n × Vec n) :=
  f z.1 + g z.2

theorem trial_probability (ha : IsCompact A) (hb : IsCompact B) (hr : 0 < r)
    {f g : Vec n → Space ι}
    (hf : MeasurePreserving f (volume.restrict (Binary.unit n)) (uniform A))
    (hg : MeasurePreserving g (volume.restrict (Binary.unit n)) (uniform (cube c r 0))) :
    ((volume.restrict (Binary.unit n)).prod (volume.restrict (Binary.unit n))).real
      (destination f g ⁻¹' B) = transfer A B c r / (vol A * cubeVol ι r) := by
  have hm : Measurable (endpoint (ι:=ι)) := by unfold endpoint; fun_prop
  rw [←endpoint_probability ha hb c hr]
  exact (hf.prod hg).measureReal_preimage (hb.measurableSet.preimage hm).nullMeasurableSet

end
end Spacings
end BasisSampling.Geometry.Exact

-- SplitCube
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {a b : ℕ}

def split (e : Fin a ⊕ Fin b ≃ Fin n) (x : Vec n) : Vec a × Vec b :=
  (fun i => x (e (.inl i)),fun j => x (e (.inr j)))

lemma full_split (e : Fin a ⊕ Fin b ≃ Fin n) :
    MeasurePreserving (split e) volume (volume.prod volume) := by
  have ha := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm
  have hb := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin a ⊕ Fin b => ℝ)).symm
  exact hb.comp ha

lemma unit_split (e : Fin a ⊕ Fin b ≃ Fin n) :
    split e ⁻¹' (Binary.unit a ×ˢ Binary.unit b) = Binary.unit n := by
  ext x
  constructor
  · intro hx i _
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact hx.1 j trivial
    | inr j => exact hx.2 j trivial
  · exact fun h => ⟨fun i _ => h _ trivial,fun i _ => h _ trivial⟩

abbrev draws (n : ℕ) := volume.restrict (Binary.unit n)

theorem split_uniform (e : Fin a ⊕ Fin b ≃ Fin n) :
    MeasurePreserving (split e) (draws n) ((draws a).prod (draws b)) := by
  have h := (full_split e).restrict_preimage
    ((Binary.unit_measurable a).prod (Binary.unit_measurable b))
  rw [unit_split,←Measure.prod_restrict] at h
  exact h

theorem single_trial {A B : Set (Space ι)} (ha : IsCompact A) (hb : IsCompact B)
    {r : ℝ} (hr : 0 < r) {c : Space ι} {f g : Vec a → Space ι}
    (hf : MeasurePreserving f (draws a) (uniform A))
    (hg : MeasurePreserving g (draws a) (uniform (cube c r 0)))
    (e : Fin a ⊕ Fin a ≃ Fin n) :
    (draws n).real ((destination f g ∘ split e) ⁻¹' B) =
      transfer A B c r / (vol A * cubeVol ι r) := by
  have hm : Measurable (destination f g) :=
    (hf.measurable.comp measurable_fst).add (hg.measurable.comp measurable_snd)
  rw [←trial_probability ha hb hr hf hg]
  exact (split_uniform e).measureReal_preimage (hb.measurableSet.preimage hm).nullMeasurableSet

end
end Spacings
end BasisSampling.Geometry.Exact

-- BoundaryRule
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {α : Type} {K : α → Set (Space ι)} {i j : α} {y : Space ι}
    {r : ℝ} {c : Space ι} {f : Vec n → Space ι}

def Select (K : α → Set (Space ι)) (i : α) (y : Space ι) (a : α) : Prop :=
  (a ≠ i → y ∈ K a) ∧ (∀ j, y ∈ K j → y ∈ K a)

def KernelTrial (K : α → Set (Space ι)) (i : α) (c : Space ι) (r : ℝ)
    (f : Vec n → Space ι) : Prop :=
  ∀ B, IsCompact B → (draws n).real (f ⁻¹' B) =
    transfer (K i) B c r / (vol (K i) * cubeVol ι r)

lemma no_overlap (hK : Tiles K) (h : KernelTrial K i c r f)
    {k : α} (hj : j ≠ k) : ∀ᵐ x ∂draws n, f x ∈ K j → f x ∉ K k := by
  have hc := (hK.compact j).inter (hK.compact k)
  have hz : volume (K j ∩ K k) = 0 := hK.separate hj
  have he : productVolume ι (K i ×ˢ (K j ∩ K k)) = 0 := by
    rw [productVolume,Measure.prod_prod,hz,mul_zero]
  have z : productVolume ι (pairs (K i) (K j ∩ K k) c r) = 0 :=
    measure_mono_null Set.inter_subset_left he
  have hh := h _ hc
  rw [transfer,measureReal_def,measureReal_def,z,ENNReal.toReal_zero,zero_div] at hh
  have hn : draws n (f ⁻¹' (K j ∩ K k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (Set.subset_univ _))
    rw [draws,Measure.restrict_apply_univ,Binary.unit_measure]
    exact ENNReal.one_ne_top
  rw [ae_iff]
  apply measure_mono_null _ ((ENNReal.toReal_eq_zero_iff _).mp hh |>.resolve_right hn)
  intro x hx
  by_contra ht
  exact hx fun h1 h2 => ht ⟨h1,h2⟩

theorem label_probability [Fintype α] (hK : Tiles K) (h : KernelTrial K i c r f)
    {a : Vec n → α} (ha : ∀ x, Select K i (f x) (a x)) (hij : i ≠ j) :
    (draws n).real {x | a x = j} = transfer (K i) (K j) c r / (vol (K i) * cubeVol ι r) := by
  rw [←h _ (hK.compact j),measureReal_def,measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hz : ∀ᵐ x ∂draws n, ∀ k, j ≠ k → f x ∈ K j → f x ∉ K k := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hj : j ≠ k
    · exact (no_overlap hK h hj).mono fun _ hv _ => hv
    · exact Filter.Eventually.of_forall fun _ h' => (hj h').elim
  filter_upwards [hz] with x hx
  apply propext
  change a x = j ↔ f x ∈ K j
  constructor
  · intro he
    rw [←he]
    exact (ha x).1 (he.symm ▸ hij.symm)
  · intro hy
    by_contra hn
    exact hx (a x) (Ne.symm hn) hy ((ha x).2 j hy)

end
end Spacings
end BasisSampling.Geometry.Exact

-- ComparisonBatch
namespace BasisSampling.Geometry.Exact
open Compute
variable {n : ℕ}

lemma Aff.represent {f : Form (Fin n)} (hf : Aff f) : ∃ u : Row n, ∀ x, u.val x = f x := by
  induction hf with
  | const h =>
    obtain ⟨q,rfl⟩ := h
    exact ⟨Row.scalar q,Row.val_scalar _⟩
  | proj i => exact ⟨Row.project i,Row.val_project _⟩
  | add _ _ h g =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := g
    exact ⟨u.plus v,fun x => by rw [Row.val_plus,hu,hv]⟩
  | mul h _ g =>
    obtain ⟨q,rfl⟩ := h
    obtain ⟨u,hu⟩ := g
    exact ⟨u.times q,fun x => by rw [Row.val_times,hu]⟩

namespace Binary.Plan
variable {α ι : Type} {k : ℕ}

def Solves (k : ℕ) (s : Set (Vec n)) (Q : Vec n → α → Prop) : Prop :=
  ∃ t : Plan n α, t.depth ≤ k ∧ ∀ x ∈ s, Q x (t.answer x)

lemma split_test {f : Form (Fin n)} (hf : Aff f) {s : Set (Vec n)} {Q : Vec n → α → Prop}
    (hy : Solves k {x | x ∈ s ∧ 0 ≤ f x} Q)
    (hn : Solves k {x | x ∈ s ∧ ¬0 ≤ f x} Q) : Solves (k+1) s Q := by
  obtain ⟨a,da,ha⟩ := hy
  obtain ⟨b,db,hb⟩ := hn
  obtain ⟨u,hu⟩ := hf.represent
  refine ⟨.ask u a b,Nat.add_le_add_right (max_le da db) _,fun x hx => ?_⟩
  rw [answer,hu]
  split
  · exact ha _ ⟨hx,by assumption⟩
  · exact hb _ ⟨hx,by assumption⟩

def Fixed (S : Finset ι) (v : ι → Form (Fin n)) (s : Set (Vec n)) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ S, 0 ≤ v i x ↔ 0 ≤ v i y

lemma ask_all (S : Finset ι) (v : ι → Form (Fin n)) (hv : ∀ i, Aff (v i))
    {s : Set (Vec n)} {Q : Vec n → α → Prop}
    (h : ∀ s' ⊆ s, Fixed S v s' → Solves k s' Q) : Solves (k+S.card) s Q := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => simpa using h s Set.Subset.rfl (fun _ _ _ _ _ hi => by simp at hi)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,←add_assoc]
    apply split_test (hv i)
    · apply ih
      intro t ht hh
      apply h t (fun x hx => (ht hx).1)
      intro x hx y hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact iff_of_true (ht hx).2 (ht hy).2
      · exact hh _ hx _ hy j hj
    · apply ih
      intro t ht hh
      apply h t (fun x hx => (ht hx).1)
      intro x hx y hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact iff_of_false (ht hx).2 (ht hy).2
      · exact hh _ hx _ hy j hj

lemma comparisons [Fintype ι] (v : ι → Form (Fin n)) (hv : ∀ i, Aff (v i))
    {Q : Vec n → α → Prop} (fallback : α)
    (h : ∀ x : Vec n, Solves k {y | ∀ i j, v i x ≤ v j x ↔ v i y ≤ v j y} Q) :
    Solves (k+Fintype.card ι*Fintype.card ι) Set.univ Q := by
  let w (a : ι × ι) := fun x => v a.2 x - v a.1 x
  rw [←Fintype.card_prod,←Finset.card_univ]
  apply ask_all _ w (fun a => (hv _).sub (hv _))
  intro s _ hs
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · exact ⟨.leaf fallback,Nat.zero_le _,by simp [he]⟩
  obtain ⟨t,ht,hu⟩ := h x
  refine ⟨t,ht,fun y hy => hu _ ?_⟩
  intro i j
  simpa only [w,sub_nonneg] using hs x hx y hy (i,j) (Finset.mem_univ _)

end Binary.Plan
end BasisSampling.Geometry.Exact

-- RationalInverse
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]

lemma inverse_rat [DecidableEq ι] (M : Matrix ι ι ℝ) (hm : ∀ i j, RatVal (M i j)) :
    ∀ i j, RatVal (M⁻¹ i j) := by
  choose q hq using hm
  let A : Matrix ι ι ℚ := Matrix.of q
  let f := Rat.castHom ℝ
  have he : f.mapMatrix A = M := Matrix.ext fun i j => hq i j
  have hd : RatVal M.det :=
    ⟨A.det,show f A.det = M.det by rw [RingHom.map_det,he]⟩
  have ha : ∀ i j, RatVal (M.adjugate i j) := by
    intro i j
    refine ⟨A.adjugate i j,?_⟩
    change f.mapMatrix A.adjugate i j = _
    rw [RingHom.map_adjugate,he]
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact hd.inv.mul (ha i j)

lemma apply_mat (M : Matrix ι ι ℝ) (hm : ∀ i j, RatVal (M i j))
    (v : Vec n → Space ι) (hv : ∀ i, Aff (fun x => v x i)) (i : ι) :
    Aff (fun x => M.mulVec (v x) i) :=
  (Exact.row M hm i).subst v hv

lemma sum_rat (a : ℕ) (i j : Fin a) : RatVal (initialSums a i j) := by
  simp only [initialSums,Matrix.of_apply]
  split
  · exact .one
  · exact .zero

lemma fixed_order {a : ℕ} (u : Vec a) (v : Vec a)
    (h : ∀ i j, u i ≤ u j ↔ v i ≤ v j) : arrange v = v ∘ Tuple.sort u := by
  have hv : Monotone (v ∘ Tuple.sort u) :=
    fun i j hij => (h _ _).mp (Tuple.monotone_sort u hij)
  exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr hv).symm

end
end Spacings
end BasisSampling.Geometry.Exact

-- LocateTile
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary.Plan
variable {m : ℕ}

def entry (σ : Order n) (k : ℕ) : Option (Fin n) :=
  if h : k < n then some (σ.symm ⟨k,h⟩) else none
def extended (y : Score n) : Option (Fin n) → ℝ
  | none => 0
  | some i => y i

lemma position (σ : Order n) (y : Score n) (k : ℕ) :
    pos σ y k = extended y (entry σ k) := by
  unfold pos entry
  split <;> rfl

lemma preserve_cone (σ : Admissible I p r) {x y : Score n}
    (h : ∀ i j, extended x i ≤ extended x j ↔ extended y i ≤ extended y j)
    (hx : ∀ j, 0 ≤ gaps σ x j) : ∀ j, 0 ≤ gaps σ y j := by
  intro j
  have hh := hx j
  simp only [gaps,diff,sub_nonneg,position] at hh ⊢
  exact (h _ _).mp hh

lemma score_aff (τ : Admissible I p r) (v : Vec m → Vector I p r)
    (hv : ∀ i, Aff (fun x => v x i)) (i : Option (Fin n)) :
    Aff (fun x => extended (score τ (v x)) i) := by
  cases i with
  | none => exact .const .zero
  | some i =>
    change Aff (fun x => ∑ j : Axis I p r, if i ∈ pre τ.val j.val then v x j else 0)
    refine Aff.sum (univ : Finset (Axis I p r)) (fun j (x : Vec m) => if i ∈ pre τ.val j.val then v x j else 0) ?_
    intro j _
    by_cases h : i ∈ pre τ.val j.val
    · simp only [if_pos h]
      exact hv _
    · simp only [if_neg h]
      exact .const .zero

lemma cost_aff (σ τ : Admissible I p r) (v : Vec m → Vector I p r)
    (hv : ∀ i, Aff (fun x => v x i)) :
    Aff (fun x => 1 - cost σ ((transform σ τ).mulVec (v x))) := by
  apply (Aff.const .one).sub
  exact Aff.sum univ (fun j x => slack I p (pre σ.val j.val) *
      (transform σ τ).mulVec (v x) j)
    fun j _ => .mul (slack_rat _ _ _) (Spacings.apply_mat _ (trans_rat σ τ) v hv _)

lemma choose_tile (hm : matroid I) (hp : Promised I p)
    (τ i : Admissible I p r) (c : Choice I p r) (v : Vec m → Vector I p r)
    (hv : ∀ j, Aff (fun x => v x j)) :
    Solves (1+(n+1)*(n+1)) Set.univ
      (fun x => Spacings.Select (tiles τ (frame τ c)) i (v x)) := by
  let w := fun x => (frame τ c).mulVec (v x)
  have hw : ∀ j, Aff (fun x => w x j) :=
    Spacings.apply_mat _ (frame_rat τ c) v hv
  rw [show n+1 = Fintype.card (Option (Fin n)) by simp]
  apply comparisons (fun j x => extended (score τ (w x)) j) (score_aff τ w hw) i
  intro x
  obtain ⟨σ,hσ⟩ := sort_exists hm hp r (score τ (w x))
  apply split_test (k:=0) (cost_aff σ τ w hw)
  · refine ⟨.leaf σ,le_rfl,fun y hy => ?_⟩
    have hc : w y ∈ cell σ τ := by
      rw [membership hm hp]
      refine ⟨?_,sub_nonneg.mp hy.2⟩
      rw [coordinates hm hp]
      exact preserve_cone σ hy.1 hσ
    exact ⟨fun _ => hc,fun _ _ => hc⟩
  · refine ⟨.leaf i,le_rfl,fun y hy => ?_⟩
    refine ⟨fun hn => (hn rfl).elim,fun j hj => ?_⟩
    have hc : w y ∈ cell σ τ := by
      refine ⟨(show w y ∈ cell j τ from hj).1,?_⟩
      rw [coordinates hm hp]
      exact preserve_cone σ hy.1 hσ
    exact (hy.2 (sub_nonneg.mpr (((membership hm hp σ τ _).mp hc).2))).elim

end Polar
end
end BasisSampling.Program

-- ProposalPlan
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary.Plan
variable {m : ℕ}

def proposal (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (b : Vector I p r) (r₀ : ℝ) :=
  Spacings.destination (place τ (frame τ c) i e) (Spacings.move e b r₀) ∘ Spacings.split a

def proposalAt (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (b : Vector I p r) (r₀ : ℝ)
    (u : Vec d) (x : Vec m) :=
  let z := Spacings.split a x
  let v := Spacings.gaps (z.1 ∘ Tuple.sort u) ∘ e
  (frame τ c)⁻¹.mulVec ((cellMap i τ).mulVec v) + Spacings.move e b r₀ z.2

lemma cell_mat_rat (i τ : Admissible I p r) (k l : Axis I p r) :
    RatVal (cellMap i τ k l) := by
  rw [cellMap,Matrix.mul_diagonal,length]
  exact (trans_rat _ _ _ _).mul (slack_rat _ _ _).inv

lemma proposal_fixed (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    {b : Vector I p r} {r₀ : ℝ} (hb : ∀ j, RatVal (b j)) (hr : RatVal r₀)
    (u : Vec d) (j : Axis I p r) :
    Aff (fun x => proposalAt τ i c e a b r₀ u x j) := by
  let w (x : Vec m) := (Spacings.split a x).1 ∘ Tuple.sort u
  have hw (l : Fin d) : Aff (fun x => w x l) := .proj (a (.inl (Tuple.sort u l)))
  let v (x : Vec m) := Spacings.gaps (w x) ∘ e
  have hv (l : Axis I p r) : Aff (fun x => v x l) :=
    Spacings.apply_mat _ (Spacings.inverse_rat _ (Spacings.sum_rat d)) w hw (e l)
  have hc := Spacings.apply_mat _ (cell_mat_rat i τ) v hv
  have ht := Spacings.apply_mat _ (Spacings.inverse_rat _ (frame_rat τ c))
    (fun x => (cellMap i τ).mulVec (v x)) hc j
  have h2 : RatVal 2 := ⟨2,by norm_num⟩
  exact ht.add ((Aff.mul (h2.mul hr) (.proj (a (.inr (e j))))).add
    (.const ((hb j).sub hr)))

def comparisonsNeeded (n d : ℕ) := 1+(n+1)*(n+1)+d*d

theorem proposal_plan (hm : matroid I) (hp : Promised I p)
    (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    {b : Vector I p r} {r₀ : ℝ} (hb : ∀ j, RatVal (b j)) (hr : RatVal r₀) :
    Solves (comparisonsNeeded n d) Set.univ (fun x =>
      Spacings.Select (tiles τ (frame τ c)) i (proposal τ i c e a b r₀ x)) := by
  let v (j : Fin d) (x : Vec m) := (Spacings.split a x).1 j
  have hv (j : Fin d) : Aff (v j) := .proj (a (.inl j))
  unfold comparisonsNeeded
  have he : 1 + (n+1)*(n+1) + d*d =
      1 + (n+1)*(n+1) + Fintype.card (Fin d)*Fintype.card (Fin d) := by simp
  rw [he]
  apply comparisons v hv i
  intro x
  let u := (Spacings.split a x).1
  obtain ⟨t,ht,hu⟩ := choose_tile hm hp τ i c _ (proposal_fixed τ i c e a hb hr u)
  refine ⟨t,ht,fun y hy => ?_⟩
  have h : proposal τ i c e a b r₀ y = proposalAt τ i c e a b r₀ u y := by
    have hs := Spacings.fixed_order u (Spacings.split a y).1 hy
    simp only [proposal,Function.comp_apply,Spacings.destination,place,scatter,
      Spacings.sample,hs,proposalAt]
  dsimp only
  rw [h]
  exact hu y trivial

end Polar
end
end BasisSampling.Program

-- DirectedPlan
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Atlas500.GroupC
variable {n : ℕ} {α : Type}

lemma chance_measure (t : Plan n α) (a : α) :
    t.chance a = (Spacings.draws n).real {x | t.answer x = a} := by
  rw [chance,region,vol,measureReal_def,measureReal_def,Spacings.draws,
    Measure.restrict_apply (t.answer_measurable a),Set.inter_comm]

theorem chance_law [Fintype α] (t : Plan n α) : law t.chance := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  have hh : ⋃ a, t.region a = unit n := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx.1,fun hx => ⟨t.answer x,hx,rfl⟩⟩
  have hd : Pairwise (Function.onFun Disjoint t.region) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have he := measureReal_iUnion_fintype (μ:=volume) hd
    (fun a => (unit_measurable n).inter (t.answer_measurable a))
    (fun a => unit_finite (s:=t.region a) Set.inter_subset_left)
  rw [hh,measureReal_def,unit_measure,ENNReal.toReal_one] at he
  exact he.symm

end BasisSampling.Geometry.Exact.Binary.Plan

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary
variable {m : ℕ}

theorem directed (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ i : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    {b : Vector I p r} {r₀ : ℝ} (hb : ∀ j, RatVal (b j)) (hq : RatVal r₀) (hr₀ : 0 < r₀) :
    ∃ t : Plan m (Admissible I p r), t.depth ≤ comparisonsNeeded n d ∧
      ∀ j, i ≠ j → t.chance j =
        transfer (tiles τ (frame τ c) i) (tiles τ (frame τ c) j) b r₀ /
          (vol (tiles τ (frame τ c) i)*cubeVol (Axis I p r) r₀) := by
  obtain ⟨t,ht,hu⟩ := proposal_plan hm hp τ i c e a hb hq
  have hk := (tiling hm hp hr τ hn).toTiles
  have h : Spacings.KernelTrial (tiles τ (frame τ c)) i b r₀ (proposal τ i c e a b r₀) :=
    fun _ hB => Spacings.single_trial (hk.compact i) hB hr₀
      (place_uniform hm hp hr τ i hn e) (Spacings.move_uniform e b hr₀) a
  refine ⟨t,ht,fun j hij => ?_⟩
  rw [Plan.chance_measure]
  exact Spacings.label_probability hk h (fun x => hu x trivial) hij

end Polar
end
end BasisSampling.Program

-- BlendPlan
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}

def liftRow (u : Row n) : Row (n+1) :=
  ⟨u.bias,Fin.cons (α:=fun _ => ℚ) 0 u.coef⟩

lemma liftRow_val (u : Row n) (x : Vec n) (a : ℝ) :
    (liftRow u).val (put a x) = u.val x := by
  rw [Row.at_head]
  simp [liftRow,Row.drop]

def raise : Plan n α → Plan (n+1) α
  | .leaf a => .leaf a
  | .ask u t s => .ask (liftRow u) (raise t) (raise s)

@[simp] lemma depth_raise (t : Plan n α) : t.raise.depth = t.depth := by
  induction t <;> simp_all [raise,depth]

lemma answer_raise (t : Plan n α) (a : ℝ) (x : Vec n) :
    t.raise.answer (put a x) = t.answer x := by
  induction t <;> simp_all [raise,answer,liftRow_val]

def blend (t s : Plan n α) : Plan (n+1) α :=
  .ask ((Row.project 0).minus (Row.scalar (1/2))) t.raise s.raise

@[simp] lemma depth_blend (t s : Plan n α) :
    (blend t s).depth = max t.depth s.depth + 1 := by simp [blend,depth]

lemma answer_blend (t s : Plan n α) (a : ℝ) (x : Vec n) :
    (blend t s).answer (put a x) = if 1/2 ≤ a then t.answer x else s.answer x := by
  simp [blend,answer,answer_raise,sub_nonneg]

lemma put_unit (a : ℝ) (x : Vec n) :
    put a x ∈ unit (n+1) ↔ a ∈ Set.Ico 0 1 ∧ x ∈ unit n := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 trivial,fun i _ => by simpa using h i.succ trivial⟩
  · rintro ⟨ha,hx⟩ i _
    cases i using Fin.cases with
    | zero => simpa
    | succ i => simpa using hx i trivial

lemma blend_region (t s : Plan n α) (w : α) :
    (fun z : ℝ × Vec n => put z.1 z.2) ⁻¹' (blend t s).region w =
      (Set.Ico (1/2:ℝ) 1 ×ˢ t.region w) ∪ (Set.Ico (0:ℝ) (1/2) ×ˢ s.region w) := by
  ext ⟨a,x⟩
  simp only [Set.mem_preimage,region,Set.mem_inter_iff,Set.mem_ofPred_eq,put_unit,
    answer_blend,Set.mem_union,Set.mem_prod,Set.mem_Ico]
  split <;> constructor
  · rintro ⟨⟨⟨_,h⟩,hx⟩,hw⟩
    exact Or.inl ⟨⟨by assumption,h⟩,hx,hw⟩
  · rintro (⟨⟨_,h⟩,hx,hw⟩|⟨⟨_,h⟩,_,_⟩)
    · exact ⟨⟨⟨by linarith,h⟩,hx⟩,hw⟩
    · linarith
  · rintro ⟨⟨⟨h,_⟩,hx⟩,hw⟩
    exact Or.inr ⟨⟨h,by linarith⟩,hx,hw⟩
  · rintro (⟨⟨h,_⟩,_,_⟩|⟨⟨h,k⟩,hx,hw⟩)
    · contradiction
    · exact ⟨⟨⟨h,by linarith⟩,hx⟩,hw⟩

lemma region_measurable (t : Plan n α) (w : α) : MeasurableSet (t.region w) :=
  (unit_measurable n).inter (t.answer_measurable w)

lemma put_preserving (n : ℕ) :
    MeasurePreserving (fun z : ℝ × Vec n => put z.1 z.2) (volume.prod volume) volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : (fun z : ℝ × Vec n => put z.1 z.2) = e := by
    funext z j
    unfold e
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_zero]
    rfl
  rw [he]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

theorem chance_blend (t s : Plan n α) (w : α) :
    (blend t s).chance w = (t.chance w + s.chance w)/2 := by
  have hd : Disjoint (Set.Ico (1/2:ℝ) 1 ×ˢ t.region w)
      (Set.Ico (0:ℝ) (1/2) ×ˢ s.region w) :=
    Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h.1.1) h'.1.2
  have h0 : volume (Set.Ico (0:ℝ) (1/2)) = ENNReal.ofReal (1/2) := by
    rw [Real.volume_Ico,sub_zero]
  have h1 : volume (Set.Ico (1/2:ℝ) 1) = ENNReal.ofReal (1/2) := by
    rw [Real.volume_Ico,show (1:ℝ) - 1/2 = 1/2 by norm_num]
  simp only [chance,vol,measureReal_def]
  rw [←(put_preserving n).measure_preimage ((blend t s).region_measurable w).nullMeasurableSet,
    blend_region,measure_union hd (measurableSet_Ico.prod (s.region_measurable w)),
    Measure.prod_prod,Measure.prod_prod,h0,h1,ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unit_finite (s:=t.region w) Set.inter_subset_left))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unit_finite (s:=s.region w) Set.inter_subset_left)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  ring

end BasisSampling.Geometry.Exact.Binary.Plan

-- LazyRow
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

-- OneStep
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {m : ℕ}

theorem one_step (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ i : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c))
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) :
    ∃ t : Plan (m+2) (Admissible I p r), t.depth ≤ comparisonsNeeded n d + 2 ∧
      ∀ j, t.chance j = lazyRow (stationary I p r) (kernel τ c) i j := by
  let b := center (Axis I p r) (N p)
  let r₀ := radius (N p)
  have hz : 1 ≤ (N p : ℝ) := by
    have h : 1 ≤ N p := by unfold N; omega
    exact_mod_cast h
  have hr₀ : 0 < r₀ := radius_pos hz
  have hq : RatVal r₀ := ⟨_,width_eq (N p)⟩
  have h2 : RatVal 2 := ⟨2,by norm_num⟩
  have hb (j) : RatVal (b j) := h2.mul hq
  have hb' (j) : RatVal ((-b) j) := (hb j).neg
  obtain ⟨u,du,hu⟩ := directed hm hp hr τ i c hn e a hb hq hr₀
  obtain ⟨v,dv,hv⟩ := directed hm hp hr τ i c hn e a hb' hq hr₀
  let w := blend u v
  have hw : w.depth ≤ comparisonsNeeded n d + 1 := by
    rw [show w = blend u v from rfl,depth_blend]
    exact Nat.add_le_add_right (max_le du dv) _
  refine ⟨blend (.leaf i) w,?_,?_⟩
  · rw [depth_blend,depth,zero_max]
    exact Nat.add_le_add_right hw 1
  · apply hold (flow hm hp hr τ c hn hs)
    intro j hij
    let K := tiles τ (frame τ c)
    have ht := tiling hm hp hr τ hn
    have he := transfer_reverse (ht.compact j) (ht.compact i) b r₀
    rw [show w = blend u v from rfl,chance_blend,hu j hij,hv j hij,←he,ht.weights]
    unfold kernel cubeFlow completed
    rw [if_neg hij,add_zero]
    change (transfer (K i) (K j) b r₀ / _ + transfer (K j) (K i) b r₀ / _)/2 = _
    rw [←add_div]
    unfold Geometry.joint
    rw [div_div,div_div]
    congr 1
    ring

end Polar
end
end BasisSampling.Program

-- PlanComposition
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
variable {a b k l : ℕ} {β : Type}

def renameRow (e : Fin a → Fin n) (u : Row a) : Row n :=
  (Row.scalar u.bias).plus (Row.linear Finset.univ u.coef (fun j => Row.project (e j)))

lemma renameRow_val (e : Fin a → Fin n) (u : Row a) (x : Vec n) :
    (renameRow e u).val x = u.val (x ∘ e) := by
  simp only [renameRow,Row.val_plus,Row.val_scalar,Row.val_linear,Row.val_project]
  rfl

def expand (e : Fin a → Fin n) (f : α → Plan n β) : Plan a α → Plan n β
  | .leaf w => f w
  | .ask u t s => .ask (renameRow e u) (expand e f t) (expand e f s)

lemma depth_expand (e : Fin a → Fin n) (f : α → Plan n β)
    (hf : ∀ i, (f i).depth ≤ l) (t : Plan a α) :
    (expand e f t).depth ≤ t.depth + l := by
  induction t with
  | leaf w => simpa [expand,depth] using hf w
  | ask u t s ht hs =>
    rw [expand,depth,depth]
    omega

lemma answer_expand (e : Fin a → Fin n) (f : α → Plan n β) (t : Plan a α)
    (x : Vec n) :
    (expand e f t).answer x = (f (t.answer (x ∘ e))).answer x := by
  induction t with
  | leaf w => rfl
  | ask u t s ht hs =>
    rw [expand,answer,answer,renameRow_val,ht,hs]
    split <;> rfl

def chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β) :=
  expand (fun i => e (.inl i))
    (fun w => expand (fun j => e (.inr j)) .leaf (f w)) t

lemma depth_chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β)
    (ht : t.depth ≤ k) (hf : ∀ i, (f i).depth ≤ l) :
    (chain e t f).depth ≤ k+l := by
  apply le_trans _ (Nat.add_le_add_right ht l)
  apply depth_expand
  intro i
  exact le_trans (depth_expand _ _ (l:=0) (fun _ => le_rfl) _) (by simpa using hf i)

lemma answer_chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β)
    (x : Vec n) :
    (chain e t f).answer x =
      (f (t.answer (Spacings.split e x).1)).answer (Spacings.split e x).2 := by
  rw [chain,answer_expand,answer_expand]
  rfl

end BasisSampling.Geometry.Exact.Binary.Plan

-- PlanProbability
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
variable {a b : ℕ} {β : Type} [Fintype α]

theorem chance_chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β)
    (w : β) :
    (chain e t f).chance w = ∑ i, t.chance i * (f i).chance w := by
  let S (i : α) := t.region i ×ˢ (f i).region w
  have hh : (chain e t f).region w = Spacings.split e ⁻¹' (⋃ i, S i) := by
    ext x
    have hu : x ∈ unit n ↔ (Spacings.split e x).1 ∈ unit a ∧
        (Spacings.split e x).2 ∈ unit b := by rw [←Spacings.unit_split e]; rfl
    simp only [S,region,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,
      hu,answer_chain]
    constructor
    · exact fun h => ⟨_,⟨h.1.1,rfl⟩,h.1.2,h.2⟩
    · rintro ⟨i,⟨hx,rfl⟩,hy,hz⟩
      exact ⟨⟨hx,hy⟩,hz⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.2.symm.trans hj.1.2)
  have hm (i : α) : MeasurableSet (S i) :=
    (t.region_measurable i).prod ((f i).region_measurable w)
  have hv (i : α) : (volume.prod volume) (S i) ≠ ⊤ := by
    unfold S
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (unit_finite Set.inter_subset_left) (unit_finite Set.inter_subset_left)
  rw [chance,vol,hh,(Spacings.full_split e).measureReal_preimage
    (MeasurableSet.iUnion hm).nullMeasurableSet,measureReal_iUnion_fintype hd hm hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chance,vol,measureReal_def,S,Measure.prod_prod,ENNReal.toReal_mul]

end BasisSampling.Geometry.Exact.Binary.Plan

-- WalkPlan
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
open Atlas500.GroupC
variable [Fintype α]
open scoped Classical

lemma propagate (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ) (k : ℕ) (j : α) :
    ∑ i, Walk.iterate μ W v k i * lazyRow μ W i j = Walk.iterate μ W v (k+1) j := by
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using
    expectation μ W v (fun i => if i = j then 1 else 0) k

theorem many [DecidableEq α] (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ) (i : α)
    (hi : ∀ j, v j = if i = j then 1 else 0) (k : ℕ)
    (h : ∀ j, ∃ t : Plan n α, t.depth ≤ k ∧ ∀ l, t.chance l = lazyRow μ W j l)
    (a : ℕ) :
    ∃ t : Plan (n*a) α, t.depth ≤ k*a ∧ ∀ l, t.chance l = Walk.iterate μ W v a l := by
  choose f hf hg using h
  induction a with
  | zero =>
    refine ⟨.leaf i,Nat.zero_le _,fun j => ?_⟩
    rw [Walk.iterate,hi]
    by_cases hij : i = j <;> simp [chance,region,answer,hij,vol,measureReal_def,unit_measure]
  | succ a ih =>
    obtain ⟨t,ht,hu⟩ := ih
    let e : Fin (n*a) ⊕ Fin n ≃ Fin (n*(a+1)) :=
      finSumFinEquiv.trans (finCongr (Nat.mul_succ n a).symm)
    refine ⟨chain e t f,?_,fun j => ?_⟩
    · rw [Nat.mul_succ k]
      exact depth_chain e t f ht hf
    rw [chance_chain,←propagate]
    exact Finset.sum_congr rfl fun j' _ => by rw [hu,hg]

end BasisSampling.Geometry.Exact.Binary.Plan
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan BitsDraw

theorem ordinary_plan (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) (e : Axis I p r ≃ Fin d) (q : ℕ) :
    ∃ t : Plan ((2*d+2)*stepsNeeded p q) (Admissible I p r),
      t.depth ≤ (comparisonsNeeded n d+2)*stepsNeeded p q ∧
        ∀ j, t.chance j = (counted hm hp hr τ c hn hs).approx q j := by
  let a : Fin d ⊕ Fin d ≃ Fin (2*d) :=
    finSumFinEquiv.trans (finCongr (two_mul d).symm)
  have hi (j : Admissible I p r) : BitsDraw.initial j = if ref I p r = j then 1 else 0 := by
    simp [BitsDraw.initial,BitsDraw.seed,eq_comm]
  exact many (stationary I p r) (kernel τ c) BitsDraw.initial (ref I p r) hi
    (comparisonsNeeded n d+2) (fun i => one_step hm hp hr τ i c hn hs e a) (stepsNeeded p q)

end Polar
end
end BasisSampling.Program

-- PolynomialClock
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def Bounded (f : ℕ → ℕ) := ∃ a b : ℕ, ∀ L, f L ≤ a*(L+1)^b

namespace Bounded
variable {f g : ℕ → ℕ}

lemma const (c : ℕ) : Bounded (fun _ => c) :=
  ⟨c,0,by simp⟩

lemma arg : Bounded (fun L => L) :=
  ⟨1,1,by simp⟩

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun L => f L + g L) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,b+d,fun L => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((h L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((k L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun L => f L * g L) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a*c,b+d,fun L => (Nat.mul_le_mul (h L) (k L)).trans ?_⟩
  rw [pow_add]
  exact le_of_eq (by ring)

lemma pow (hf : Bounded f) (d : ℕ) : Bounded (fun L => f L ^ d) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^d,b*d,fun L => ?_⟩
  rw [pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (h L) _

lemma majorant (hf : Bounded f) : ∃ a b, ∀ L, f L ≤ poly a b L := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a,b,fun L => (h L).trans ?_⟩
  unfold poly
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

lemma clock (a b : ℕ) : Bounded (poly a b) :=
  ⟨a+1,b+1,fun _ => le_rfl⟩

end Bounded

def walkLength (L : ℕ) :=
  2 * (4*(2*(L+2))^2 + (L+2)^3 + 1) * (65536*(2*(L+2))^3)^2

def work (L : ℕ) :=
  let D := 2*(L+2)
  (Polar.comparisonsNeeded L D + 2)*walkLength L + 2*((2*D+2)*walkLength L)

lemma walkLength_bound : Bounded walkLength := by
  have h := Bounded.arg.add (Bounded.const 2)
  have g := (Bounded.const 2).mul h
  exact ((Bounded.const 2).mul ((((Bounded.const 4).mul (g.pow 2)).add
    (h.pow 3)).add (.const 1))).mul (((Bounded.const 65536).mul (g.pow 3)).pow 2)

lemma work_bound : Bounded work := by
  have h := Bounded.arg.add (Bounded.const 1)
  have g := (Bounded.const 2).mul (Bounded.arg.add (Bounded.const 2))
  have b := (((Bounded.const 1).add (h.mul h)).add (g.mul g)).add (.const 2)
  exact (b.mul walkLength_bound).add ((Bounded.const 2).mul
    ((((Bounded.const 2).mul g).add (.const 2)).mul walkLength_bound))

end Stream
end
end BasisSampling.Program

-- ExpectedClock
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Polar Rare
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma steps_le (p : Fin n → ℚ) :
    stepsNeeded p (precise (encode p)) ≤ walkLength (encode p).length := by
  have hn := input_scale p
  unfold stepsNeeded precise inverseGap walkLength
  gcongr

lemma threshold_le {d : ℕ} (e : Axis I p r ≃ Fin d) {α : Type}
    (t : Plan ((2*d+2)*stepsNeeded p (precise (encode p))) α)
    (ht : t.depth ≤ (comparisonsNeeded n d+2)*stepsNeeded p (precise (encode p))) :
    t.threshold ≤ work (encode p).length := by
  have hd : d ≤ 2*((encode p).length+2) := by
    have hu := (axis_size I p r).trans (input_scale p)
    simpa only [Fintype.card_congr e,Fintype.card_fin] using hu
  have hn := dimension_le p
  have hw := steps_le p
  unfold threshold
  refine (Nat.add_le_add_right ht _).trans ?_
  unfold work comparisonsNeeded
  dsimp only
  gcongr

lemma factor_nn (d : ℕ) : 0 ≤ priceFactor d := by
  unfold priceFactor
  exact add_nonneg zero_le_one (tsum_nonneg fun l => by unfold momentPrice; positivity)

def upper (a b c L : ℕ) :=
  2*poly a b L + 2 + (a+1)*((L+work L+1)^(b+1+1)*c)

lemma upper_bound (a b c : ℕ) : Bounded (upper a b c) := by
  have h := (Bounded.arg.add work_bound).add (.const 1)
  exact ((((Bounded.const 2).mul (.clock a b)).add (.const 2))).add
    ((Bounded.const (a+1)).mul ((h.pow (b+1+1)).mul (.const c)))

theorem price_uniform (a b : ℕ) : ∃ A B, ∀ {m : ℕ} {α : Type} (t : Plan m α)
    (L s : ℕ), t.threshold ≤ work L → s ≤ poly a b L →
    priceTree t L (b+1) s ((a:ℝ)+1) ≤ (poly A B L : ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (priceFactor (b+1))
  obtain ⟨A,B,h⟩ := (upper_bound a b c).majorant
  refine ⟨A,B,fun t L s ht hs => le_trans ?_ (Nat.cast_le.mpr (h L))⟩
  have hn := factor_nn (b+1)
  unfold priceTree upper
  push_cast
  gcongr

end Stream
end
end BasisSampling.Program

-- PlanDraw
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Rare
variable {n m : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q R : Type} {P : Block 3 Q} {U : Block 3 R}

def finished (i : Admissible I p r) (s : Store 3) : Prop :=
  ∃ b, s = Pass.ready i.val b

def Evaluates (U : Block 3 R) (P : Block 3 Q) (t : Plan m (Admissible I p r))
    (a b : ℕ) :=
  let x := encode p
  ∃ (L : Layout m) (v : Store 3) (s : ℕ),
    Exec U (ask I) (buffer x false []) v s ∧ s ≤ poly a b x.length ∧
    Ended t L finished 0 (start m) v ∧
    Refinement P (ask I) t L finished x.length (b+1) ((a:ℝ)+1)

theorem ordinary_draw (a b : ℕ) : ∃ A B, ∀ {n m : ℕ} {I : Subsets n → Prop}
    {p : Fin n → ℚ} {r : Order n} (t : Plan m (Admissible I p r)),
    t.threshold ≤ work (encode p).length → Evaluates U P t a b →
    Draw (sample U P) (ask I) (encode p) false t.chance (poly A B (encode p).length) := by
  obtain ⟨A,B,hAB⟩ := price_uniform a b
  refine ⟨A,B,?_⟩
  intro n m I p r t ht h
  obtain ⟨L,v,s,hu,hs,hv,hp⟩ := h
  intro z f hf
  let g (i : Admissible I p r) := f i.val
  have hc : ∀ i y, finished i y → masksOut f y (g i) := by
    rintro i _ ⟨b,rfl⟩
    exact ⟨i.val,b,rfl,rfl⟩
  have hh := sample_tree (z:=z) (g:=g) (by positivity) (fun i => hf i.val) hc hu hv hp
  apply hh.increase
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hAB t _ s ht hs) (fee_nonneg z)) _

end Stream
end
end BasisSampling.Program

-- RepeatedPlan
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
open Atlas500.GroupC

def repeatPlan (f : α → Plan n α) (i : α) : (m : ℕ) → Plan (n*m) α
  | 0 => .leaf i
  | k+1 => chain (finSumFinEquiv.trans (finCongr (Nat.mul_succ n k).symm))
      (repeatPlan f i k) f

lemma repeat_depth {f : α → Plan n α} (i : α) (k : ℕ) (h : ∀ j, (f j).depth ≤ k)
    (m : ℕ) : (repeatPlan f i m).depth ≤ k*m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [repeatPlan,Nat.mul_succ k]
    exact depth_chain _ _ _ ih h

theorem repeat_chance [Fintype α] [DecidableEq α] {f : α → Plan n α}
    (i : α) (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ)
    (hi : ∀ j, v j = if i = j then 1 else 0)
    (h : ∀ j l, (f j).chance l = lazyRow μ W j l)
    (m : ℕ) (l : α) :
    (repeatPlan f i m).chance l = Walk.iterate μ W v m l := by
  induction m generalizing l with
  | zero =>
    rw [Walk.iterate,hi,repeatPlan]
    by_cases hil : i = l <;> simp [chance,region,answer,hil,vol,measureReal_def,unit_measure]
  | succ m ih =>
    rw [repeatPlan,chance_chain,←propagate]
    exact Finset.sum_congr rfl fun j _ => by rw [ih,h]

end BasisSampling.Geometry.Exact.Binary.Plan

-- WalkRule
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan BitsDraw Rare

def side (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (s : Bool) :=
  if s then center (Axis I p r) (N p) else -center (Axis I p r) (N p)

abbrev twin (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2*d) :=
  finSumFinEquiv.trans (finCongr (two_mul d).symm)

structure Rule (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r ≃ Fin d) where
  tree : Admissible I p r → Bool → Plan (2*d) (Admissible I p r)
  depth : ∀ i s, (tree i s).depth ≤ comparisonsNeeded n d
  select : ∀ i s x, Spacings.Select (tiles τ (frame τ c)) i
    (proposal τ i c e (twin d) (side I p r s) (radius (N p)) x) ((tree i s).answer x)

theorem rules_exist (hm : matroid I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r ≃ Fin d) :
    Nonempty (Rule τ c e) := by
  have hq : RatVal (radius (N p)) := ⟨_,width_eq (N p)⟩
  have h2 : RatVal 2 := ⟨2,by norm_num⟩
  have hb (s : Bool) (j) : RatVal (side I p r s j) := by
    cases s
    · exact (h2.mul hq).neg
    · exact h2.mul hq
  have h (i : Admissible I p r) (s : Bool) := proposal_plan hm hp τ i c e (twin d) (hb s) hq
  unfold Solves at h
  choose t ht hu using h
  exact ⟨t,ht,fun i s x => hu i s x trivial⟩

namespace Rule
variable {τ : Admissible I p r} {c : Choice I p r} {e : Axis I p r ≃ Fin d}
    (R : Rule τ c e)

def advance (i : Admissible I p r) :=
  blend (.leaf i) (blend (R.tree i true) (R.tree i false))

lemma depth_advance (i : Admissible I p r) :
    (R.advance i).depth ≤ comparisonsNeeded n d + 2 := by
  simp only [advance,depth_blend,Plan.depth,zero_max]
  exact Nat.add_le_add_right (Nat.add_le_add_right (max_le (R.depth i true) (R.depth i false)) _) _

lemma to_target (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (i : Admissible I p r) (s : Bool) (j : Admissible I p r)
    (hij : i ≠ j) :
    (R.tree i s).chance j =
      transfer (tiles τ (frame τ c) i) (tiles τ (frame τ c) j)
        (side I p r s) (radius (N p)) /
          (vol (tiles τ (frame τ c) i)*cubeVol (Axis I p r) (radius (N p))) := by
  have hk := (tiling hm hp hr τ hn).toTiles
  have hz : 1 ≤ (N p : ℝ) := by
    have h : 1 ≤ N p := by unfold N; omega
    exact_mod_cast h
  have h : Spacings.KernelTrial (tiles τ (frame τ c)) i (side I p r s) (radius (N p))
      (proposal τ i c e (twin d) (side I p r s) (radius (N p))) :=
    fun _ hB => Spacings.single_trial (hk.compact i) hB (radius_pos hz)
      (place_uniform hm hp hr τ i hn e) (Spacings.move_uniform e _ (radius_pos hz)) (twin d)
  rw [Plan.chance_measure]
  exact Spacings.label_probability hk h (R.select i s) hij

lemma advance_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) (i j : Admissible I p r) :
    (R.advance i).chance j = lazyRow (stationary I p r) (kernel τ c) i j := by
  refine hold (flow hm hp hr τ c hn hs) _ i ?_ j
  intro l hil
  have ht := tiling hm hp hr τ hn
  have he := transfer_reverse (ht.compact l) (ht.compact i)
    (center (Axis I p r) (N p)) (radius (N p))
  rw [chance_blend,R.to_target hm hp hr hn i true l hil,R.to_target hm hp hr hn i false l hil]
  simp only [side,if_true,Bool.false_eq_true,if_false]
  rw [←he,ht.weights]
  unfold kernel cubeFlow completed
  rw [if_neg hil,add_zero,←add_div]
  unfold Geometry.joint
  rw [div_div,div_div]
  congr 1
  ring

end Rule
end Polar
end
end BasisSampling.Program

-- DeterministicRoutines
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan BitsDraw Rare _root_.BasisSampling.Program.Stream

namespace Rule
variable {τ : Admissible I p r} {c : Choice I p r} {e : Axis I p r ≃ Fin d}
    (R : Rule τ c e)

def plan := repeatPlan R.advance (ref I p r) (stepsNeeded p (precise (encode p)))

lemma work_le : R.plan.threshold ≤ work (encode p).length :=
  threshold_le e _ (repeat_depth (ref I p r) _ R.depth_advance _)

lemma plan_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    R.plan.chance = (counted hm hp hr τ c hn hs).approx (precise (encode p)) := by
  have hi (j : Admissible I p r) : BitsDraw.initial j = if ref I p r = j then 1 else 0 := by
    simp [BitsDraw.initial,BitsDraw.seed,eq_comm]
  exact funext (repeat_chance _ _ _ _ hi (R.advance_law hm hp hr hn hs) _)

end Rule

variable {Q S T V : Type}
def Routines (H : Block 3 T) (F : Block 3 V) (U : Block 3 S) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hm : matroid I) (hp : Promised I p) :=
  let r := chainOrder I p
  let τ := ref I p r
  let hr := maximal_order hm hp
  ∃ (c : Choice I p r) (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let z := counted hm hp hr τ c hn hs
    let x := encode p
    let t := z.table hm hp hr (precise x) xs hu hall
    (∃ (d : ℕ) (e : Axis I p r ≃ Fin d) (R : Rule τ c e), Evaluates H F R.plan a b) ∧
    ∃ (y : Bits) (v : Bool) (s d : ℕ),
      Exec U (ask I) (buffer x false []) (state y v t.bits []) s ∧
      Decoder P (ask I) t y v d ∧ Scale (x.length+2) K s ∧ Scale (x.length+2) K d

theorem reduce_to_routines [Fintype Q] [Fintype S] [Fintype T] [Fintype V]
    (H : Block 3 T) (F : Block 3 V) (U : Block 3 S) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p), Routines H F U P a b K I p hm hp) :
    Atlas500.GroupC.TCS2861 := by
  obtain ⟨A,B,hAB⟩ := ordinary_draw (U:=H) (P:=F) a b
  apply reduce_to_executions (BitsDraw.sample H F) U P A B K
  intro n hn I p hm hp
  obtain ⟨c,hc,hs,xs,hu,hall,⟨d,e,R,hR⟩,hrest⟩ := h n hn I p hm hp
  refine ⟨c,hc,hs,xs,hu,hall,?_,hrest⟩
  have he := hAB _ R.work_le hR
  rw [R.plan_law hm hp (maximal_order hm hp) hc hs] at he
  exact he

end Polar
end
end BasisSampling.Program

-- EllipsoidCut
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

def ball (n : ℕ) := {z : Fin n → ℝ | z ⬝ᵥ z ≤ 1}
def dilation (t : ℝ) := 1 + 4*t^2
def shrinkMap (t : ℝ) (v : Fin n → ℝ) :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - t • Matrix.vecMulVec v v
def update (t : ℝ) (v : Fin n → ℝ) := dilation t • shrinkMap t v

lemma amount {h q : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) (hq : q ≤ 1)
    (hl : -1 ≤ h) (hh : h ≤ t) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2*t ∧ a - t*(h+a*q) = t := by
  have hp : 0 < 1-t*q := by nlinarith
  refine ⟨t*(1+h)/(1-t*q),div_nonneg (mul_nonneg ht.le (by linarith)) hp.le,?_,?_⟩
  · rw [div_le_iff₀ hp]
    have hu : 1+h ≤ 2*(1-t*q) := by nlinarith
    nlinarith
  · field_simp
    ring

lemma inside {a : ℝ} (ht : 0 < t) (hv : v ∈ ball n) (hz : z ∈ ball n)
    (hh : v ⬝ᵥ z ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 2*t) :
    (z + a • v) ⬝ᵥ (z + a • v) ≤ dilation t ^ 2 := by
  have hq : v ⬝ᵥ v ≤ 1 := hv
  have hs : z ⬝ᵥ z ≤ 1 := hz
  have h1 : a * (v ⬝ᵥ z) ≤ 2*t^2 := by nlinarith
  have h2 : a^2 * (v ⬝ᵥ v) ≤ 4*t^2 := by
    have hu := mul_le_mul_of_nonneg_left hq (sq_nonneg a)
    nlinarith
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm z v,dilation]
  nlinarith only [h1,h2,hs,sq_nonneg (t^2)]

lemma act (v z : Fin n → ℝ) (t : ℝ) :
    (shrinkMap t v).mulVec z = z - (t * (v ⬝ᵥ z)) • v := by
  rw [shrinkMap,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
  ext i
  simp [Matrix.mulVec,Matrix.vecMulVec,dotProduct,Finset.mul_sum,mul_left_comm,mul_comm]

theorem cut (ht : 0 < t) (ht' : t ≤ 1/4) (hv : v ∈ ball n) (hz : z ∈ ball n)
    (hl : -1 ≤ v ⬝ᵥ z) (hh : v ⬝ᵥ z ≤ t) :
    ∃ y ∈ ball n, (update t v).mulVec y = z + t • v := by
  obtain ⟨a,ha,ha',he⟩ := amount ht ht' (show v ⬝ᵥ v ≤ 1 from hv) hl hh
  have hd : 0 < dilation t := by unfold dilation; positivity
  refine ⟨(dilation t)⁻¹ • (z + a • v),?_,?_⟩
  · unfold ball
    simp only [Set.mem_ofPred_eq,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←pow_two,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact inside ht hv hz hh ha ha'
  · rw [update,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_inv_smul₀ hd.ne',act,
      dotProduct_add,dotProduct_smul,smul_eq_mul,add_sub_assoc,←sub_smul,he]

end
end BasisSampling.Geometry.Ellipsoid

-- EllipsoidVolume
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

lemma shrink_det (t : ℝ) (v : Fin n → ℝ) :
    (shrinkMap t v).det = 1 - t * (v ⬝ᵥ v) := by
  let A : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ => t * v i
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ i => v i
  have he : A * B = t • Matrix.vecMulVec v v := by
    ext i j
    simp [A,B,Matrix.mul_apply,Matrix.vecMulVec,mul_assoc]
  rw [shrinkMap,←he,Matrix.det_one_sub_mul_comm,Matrix.det_unique]
  simp [Matrix.mul_apply,A,B,dotProduct,Finset.mul_sum,mul_left_comm]

lemma expanded {x : ℝ} (hx : 0 ≤ x) (h : 2*(n:ℝ)*x ≤ 1) :
    (1+x)^n ≤ 1 + 2*n*x := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast at h ⊢
    have hu : 2*(k:ℝ)*x ≤ 1 := by linarith
    have hh := mul_le_mul_of_nonneg_right hu hx
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (ih hu) (by linarith : 0 ≤ 1+x)).trans (by linarith)

lemma shrinking (ht : 0 < t) (ht' : t ≤ 1/4) (hv : v ∈ ball n)
    (hl : 16*(n:ℝ)*t ≤ v ⬝ᵥ v) :
    0 < (update t v).det ∧ (update t v).det ≤ 1 - t * (v ⬝ᵥ v) / 2 := by
  have hq : v ⬝ᵥ v ≤ 1 := hv
  have hb : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hc : 0 < 1 - t * (v ⬝ᵥ v) := by nlinarith
  have ha : 2*(n:ℝ)*(4*t^2) ≤ t*(v ⬝ᵥ v)/2 := by nlinarith
  have he := expanded (n:=n) (show 0 ≤ 4*t^2 by positivity) (ha.trans (by linarith))
  rw [update,Matrix.det_smul,Fintype.card_fin,shrink_det]
  refine ⟨mul_pos (pow_pos (by unfold dilation; positivity) _) hc,?_⟩
  apply (mul_le_mul_of_nonneg_right (he.trans (add_le_add_right ha 1)) hc.le).trans
  nlinarith only [sq_nonneg (t*(v ⬝ᵥ v))]

end
end BasisSampling.Geometry.Ellipsoid

-- RoundedNormal
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

def precision (n : ℕ) := 16*n^3
def height (w : Fin n → ℤ) := Finset.univ.sup (fun i => (w i).natAbs)
def coarse (w : Fin n → ℤ) (i : Fin n) : ℤ :=
  (precision n : ℤ) * w i / height w
def direction (w : Fin n → ℤ) (i : Fin n) : ℝ :=
  (coarse w i : ℝ) / ((n:ℝ)*precision n)

lemma precision_pos (hn : 0 < n) : 0 < precision n := by unfold precision; positivity

variable {w : Fin n → ℤ}
lemma height_pos (hw : w ≠ 0) : 0 < height w := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hi) (Finset.le_sup (f:=fun k => (w k).natAbs) (Finset.mem_univ i))

lemma w_le (w : Fin n → ℤ) (i : Fin n) : |w i| ≤ (height w:ℤ) := by
  rw [←Int.natCast_natAbs]
  exact_mod_cast (show (w i).natAbs ≤ height w from Finset.le_sup (f:=fun k => (w k).natAbs) (Finset.mem_univ _))

lemma coarse_bound (w : Fin n → ℤ) (i : Fin n) :
    |coarse w i| ≤ (precision n:ℤ) := by
  by_cases hw : w = 0
  · simp [coarse,hw]
  have hb : (0:ℤ) < height w := by exact_mod_cast height_pos hw
  have hp : (0:ℤ) ≤ precision n := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp (w_le w i)
  apply abs_le.mpr
  constructor
  · rw [coarse,Int.le_ediv_iff_mul_le hb,neg_mul,←mul_neg]
    exact mul_le_mul_of_nonneg_left h₁ hp
  · apply le_of_mul_le_mul_right _ hb
    exact (Int.ediv_mul_le _ hb.ne').trans (mul_le_mul_of_nonneg_left h₂ hp)

lemma coarse_peak (hw : w ≠ 0) :
    ∃ i, |coarse w i| = (precision n:ℤ) := by
  obtain ⟨j,_⟩ := Function.ne_iff.mp hw
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨j,Finset.mem_univ _⟩ (fun k => (w k).natAbs)
  have he : |w i| = (height w:ℤ) := by rw [←Int.natCast_natAbs,height,hi]
  have hb : (height w : ℤ) ≠ 0 := by exact_mod_cast (height_pos hw).ne'
  refine ⟨i,?_⟩
  unfold coarse
  rcases le_total 0 (w i) with h|h
  · rw [abs_of_nonneg h] at he
    rw [he,Int.mul_ediv_cancel _ hb,abs_of_nonneg (by positivity)]
  · rw [abs_of_nonpos h] at he
    rw [show w i = -(height w:ℤ) by linarith,mul_neg,←neg_mul,Int.mul_ediv_cancel _ hb,
      abs_neg,abs_of_nonneg (by positivity)]

lemma residual_bound (hw : w ≠ 0) (i : Fin n) :
    |(coarse w i:ℝ) * (height w:ℝ) - (precision n:ℝ) * w i| ≤ height w := by
  have hb : (0:ℤ) < height w := by exact_mod_cast height_pos hw
  have hu := Int.lt_ediv_add_one_mul_self ((precision n : ℤ) * w i) hb
  have hl := Int.ediv_mul_le ((precision n : ℤ) * w i) hb.ne'
  have he : |coarse w i * (height w:ℤ) - (precision n:ℤ) * w i| ≤ height w := by
    unfold coarse
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact_mod_cast he

end
end BasisSampling.Geometry.Ellipsoid

-- DirectionSize
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
variable {w : Fin n → ℤ}

lemma coordinate (hz : z ∈ ball n) (i : Fin n) : |z i| ≤ 1 := by
  have he : z i * z i ≤ 1 := le_trans
    (Finset.single_le_sum (f:=fun i => z i*z i) (fun j _ => mul_self_nonneg (z j))
      (Finset.mem_univ i)) hz
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

lemma dot_bound (hz : z ∈ ball n) (a : ℝ) (hu : ∀ i, |v i| ≤ a) :
    |v ⬝ᵥ z| ≤ (n:ℝ)*a := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h (i : Fin n) : |v i*z i| ≤ a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (coordinate hz i)).trans (hu i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

lemma direction_coord (hn : 0 < n) (w : Fin n → ℤ) (i : Fin n) :
    |direction w i| ≤ 1/(n:ℝ) := by
  have hp : (0:ℝ) < precision n := by exact_mod_cast precision_pos hn
  have hu : |(coarse w i:ℝ)| ≤ (precision n:ℝ) := by exact_mod_cast coarse_bound w i
  rw [direction,abs_div,abs_of_pos (show (0:ℝ) < n * (precision n:ℝ) by positivity),
    div_le_iff₀ (by positivity),one_div,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]
  exact hu

lemma direction_ball (hn : 0 < n) (w : Fin n → ℤ) : direction w ∈ ball n := by
  have h (i : Fin n) : direction w i * direction w i ≤ 1/(n:ℝ) := by
    have hu := direction_coord hn w i
    have h1 : (1:ℝ)/n ≤ 1 := by
      exact div_le_self zero_le_one (by exact_mod_cast hn)
    rw [←sq,←sq_abs]
    nlinarith [abs_nonneg (direction w i)]
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div,div_self (by positivity : (n:ℝ) ≠ 0)] at hu
  exact hu

lemma direction_lower (hn : 0 < n) (hw : w ≠ 0) :
    1/(n:ℝ)^2 ≤ direction w ⬝ᵥ direction w := by
  obtain ⟨i,hi⟩ := coarse_peak hw
  have hp : (0:ℝ) < precision n := by exact_mod_cast precision_pos hn
  have hh : |(coarse w i:ℝ)| = (precision n:ℝ) := by exact_mod_cast hi
  have he : |direction w i| = 1/(n:ℝ) := by
    rw [direction,abs_div,abs_of_pos (show (0:ℝ) < n * (precision n:ℝ) by positivity),hh]
    field_simp
  have hu := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => direction w j * direction w j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [←sq,←sq_abs,he,div_pow,one_pow] at hu
  exact hu

end
end BasisSampling.Geometry.Ellipsoid

-- DirectionCut
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
variable {w : Fin n → ℤ}

def pace (n : ℕ) : ℝ := 1 / precision n
def rate (n : ℕ) := 32*n^5
def vector (w : Fin n → ℤ) : Fin n → ℝ := fun i => w i

lemma pace_bounds (hn : 0 < n) : 0 < pace n ∧ pace n ≤ 1/4 := by
  have hh : (4:ℝ) ≤ precision n := by
    have hu : 1 ≤ n^3 := Nat.one_le_pow _ _ hn
    exact_mod_cast (show 4 ≤ precision n by unfold precision; omega)
  unfold pace
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hh⟩

lemma approximate (hn : 0 < n) (hw : w ≠ 0) (hz : z ∈ ball n)
    (hx : vector w ⬝ᵥ z ≤ 0) :
    direction w ⬝ᵥ z ≤ pace n := by
  have hp : (0:ℝ) < precision n := by exact_mod_cast precision_pos hn
  have hb : (0:ℝ) < height w := by exact_mod_cast height_pos hw
  let c : ℝ := n * (precision n:ℝ) * (height w:ℝ)
  let u := c • direction w - (precision n:ℝ) • vector w
  have hu (i : Fin n) : |u i| ≤ height w := by
    change |c * direction w i - (precision n:ℝ) * w i| ≤ _
    have he : c * direction w i = (coarse w i:ℝ) * height w := by
      unfold c direction
      field_simp
    rw [he]
    exact residual_bound hw i
  have h := (abs_le.mp (dot_bound hz _ hu)).2
  rw [show u = c • direction w - (precision n:ℝ) • vector w from rfl,sub_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h
  have hc : 0 < c := by unfold c; positivity
  apply le_of_mul_le_mul_left _ hc
  rw [show c * pace n = n * (height w:ℝ) by unfold c pace; field_simp]
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos hp.le hx]

theorem rounded_cut (hn : 0 < n) (hw : w ≠ 0) (hz : z ∈ ball n)
    (hx : vector w ⬝ᵥ z ≤ 0) :
    ∃ y ∈ ball n, (update (pace n) (direction w)).mulVec y = z + pace n • direction w := by
  have hu := dot_bound hz _ (direction_coord hn w)
  rw [mul_one_div,div_self (by positivity : (n:ℝ) ≠ 0)] at hu
  exact cut (pace_bounds hn).1 (pace_bounds hn).2 (direction_ball hn w) hz
    (abs_le.mp hu).1 (approximate hn hw hz hx)

theorem progress (hn : 0 < n) (hw : w ≠ 0) :
    0 < (update (pace n) (direction w)).det ∧
      (update (pace n) (direction w)).det ≤ 1 - 1/(rate n : ℝ) := by
  have hh := direction_lower hn hw
  have he : 16*(n:ℝ)*pace n = 1/(n:ℝ)^2 := by
    unfold pace precision
    push_cast
    field_simp
  have he' : pace n*(1/(n:ℝ)^2)/2 = 1/(rate n : ℝ) := by
    unfold pace precision rate
    push_cast
    field_simp
    ring
  obtain ⟨hp,hu⟩ := shrinking (pace_bounds hn).1 (pace_bounds hn).2
    (direction_ball hn w) (he.le.trans hh)
  refine ⟨hp,hu.trans ?_⟩
  rw [←he']
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (pace_bounds hn).1.le) (by norm_num)) _

end
end BasisSampling.Geometry.Ellipsoid

-- IntegerEllipsoid
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def realMat (M : Mat n) := (Int.castRingHom ℝ).mapMatrix M

def denom (n : ℕ) := n*precision n
def inner (n : ℕ) := precision n * (denom n)^2
def factor (n : ℕ) := (precision n)^2 * inner n
def stride (n : ℕ) := (precision n)^2 * denom n

lemma factor_pos (hn : 0 < n) : 0 < factor n := by
  have hp := precision_pos hn
  unfold factor inner denom
  positivity

def rankOne (w : Fin n → ℤ) : Mat n :=
  (((precision n:ℤ)^2+4):ℤ) •
    ((inner n:ℤ) • (1 : Mat n) - Matrix.vecMulVec (coarse w) (coarse w))

lemma cast_rankOne (hn : 0 < n) (w : Fin n → ℤ) :
    realMat (rankOne w) = (factor n:ℝ) • update (pace n) (direction w) := by
  have hk : (0:ℝ) < precision n := by exact_mod_cast precision_pos hn
  ext i j
  change ((rankOne w i j:ℤ):ℝ) = _
  simp only [rankOne,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,
    smul_eq_mul,update,dilation,shrinkMap,pace,direction,factor,inner,denom,Matrix.one_apply]
  split <;> push_cast <;> field_simp

lemma cast_stride (hn : 0 < n) (w : Fin n → ℤ) :
    (stride n:ℝ) • vector (coarse w) =
      (factor n:ℝ) • (pace n • direction w) := by
  have hk : (0:ℝ) < precision n := by exact_mod_cast precision_pos hn
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,stride,vector,direction,factor,inner,denom,pace]
  push_cast
  field_simp

structure Frame (n : ℕ) where
  b : Fin n → ℤ
  A : Mat n
  d : ℕ

namespace Frame
def start (n : ℕ) : Frame n := ⟨0,(n:ℤ) • (1 : Mat n),1⟩

def normal (E : Frame n) (a : Fin n → ℤ) := Matrix.vecMul a E.A
def next (E : Frame n) (a : Fin n → ℤ) : Frame n :=
  let w := E.normal a
  ⟨(factor n:ℤ) • E.b - (stride n:ℤ) • E.A.mulVec (coarse w),E.A * rankOne w,E.d * factor n⟩

def center (E : Frame n) := (E.d:ℝ)⁻¹ • vector E.b
def basis (E : Frame n) := (E.d:ℝ)⁻¹ • realMat E.A
def point (E : Frame n) (x : Fin n → ℝ) := E.center + E.basis.mulVec x
def region (E : Frame n) := E.point '' ball n

lemma basis_next (hn : 0 < n) (E : Frame n) (a : Fin n → ℤ) :
    (E.next a).basis = E.basis * update (pace n) (direction (E.normal a)) := by
  have hf : (factor n:ℝ) ≠ 0 := by exact_mod_cast (factor_pos hn).ne'
  simp only [basis,next,realMat,map_mul,Nat.cast_mul]
  rw [show (Int.castRingHom ℝ).mapMatrix (rankOne (E.normal a)) = _ from
    cast_rankOne hn (E.normal a),Matrix.mul_smul,smul_smul,mul_inv, mul_assoc,
    inv_mul_cancel₀ hf,mul_one,Matrix.smul_mul]

lemma center_next (hn : 0 < n) (E : Frame n) (a : Fin n → ℤ) :
    (E.next a).center =
      E.center - E.basis.mulVec (pace n • direction (E.normal a)) := by
  let w := E.normal a
  have hf : (factor n:ℝ) ≠ 0 := by exact_mod_cast (factor_pos hn).ne'
  have he : vector (E.A.mulVec (coarse w)) = (realMat E.A).mulVec (vector (coarse w)) :=
    funext ((Int.castRingHom ℝ).map_mulVec E.A (coarse w))
  have hh : vector (E.next a).b = (factor n:ℝ) • vector E.b -
      (stride n:ℝ) • vector (E.A.mulVec (coarse w)) := by
    ext i
    simp [next,vector,Pi.smul_apply,smul_eq_mul,w]
  rw [center,hh,he,←Matrix.mulVec_smul,cast_stride hn,Matrix.mulVec_smul,
    ←smul_sub,smul_smul,show (E.next a).d = E.d*factor n from rfl,
    Nat.cast_mul,mul_inv,mul_assoc,inv_mul_cancel₀ hf,mul_one,smul_sub,
    center,basis,Matrix.smul_mulVec]

end Frame
end
end BasisSampling.Geometry.Ellipsoid

-- IntegerUpdate
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
namespace Frame
variable {E : Frame n} {a : Fin n → ℤ} {x : Fin n → ℝ}

lemma start_basis (n : ℕ) : (start n).basis = (n:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [basis,start,Nat.cast_one,inv_one,one_smul]
  ext i j
  change ((((n:ℤ) • (1 : Mat n)) i j : ℤ):ℝ) = _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp

lemma start_det (n : ℕ) : (start n).basis.det = (n:ℝ)^n := by
  rw [start_basis,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]

lemma start_covers (hn : 0 < n) (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    x ∈ (start n).region := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : x ⬝ᵥ x ≤ (n:ℝ) := by
    have hh (i : Fin n) : x i * x i ≤ 1 := by
      have hl : 0 ≤ x i := hx.1 i
      have hh : x i ≤ 1 := hx.2 i
      nlinarith
    simpa [dotProduct] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  refine ⟨(n:ℝ)⁻¹ • x,?_,?_⟩
  · change _ ⬝ᵥ _ ≤ (1:ℝ)
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←pow_two,
      inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    nlinarith
  · rw [point,start_basis,Matrix.smul_mulVec,Matrix.one_mulVec,smul_inv_smul₀ hp.ne']
    have h : (start n).center = 0 := by ext; simp [start,center,vector]
    rw [h,zero_add]

lemma strict (h : vector a ⬝ᵥ E.point z < vector a ⬝ᵥ E.center) :
    vector (E.normal a) ⬝ᵥ z < 0 := by
  have he : Matrix.vecMul (vector a) (realMat E.A) = vector (E.normal a) :=
    (funext ((Int.castRingHom ℝ).map_vecMul E.A a)).symm
  rw [point,dotProduct_add,add_lt_iff_neg_left,basis,Matrix.dotProduct_mulVec,
    Matrix.vecMul_smul,he,smul_dotProduct,smul_eq_mul] at h
  exact lt_of_not_ge fun hn => (not_lt.mpr (mul_nonneg (by positivity) hn)) h

lemma keep (hn : 0 < n) (hx : x ∈ E.region)
    (h : vector a ⬝ᵥ x < vector a ⬝ᵥ E.center) :
    x ∈ (E.next a).region ∧ E.normal a ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hs := strict h
  have hw : E.normal a ≠ 0 := by
    intro he
    rw [he,show vector (0 : Fin n → ℤ) = 0 by ext; simp [vector],zero_dotProduct] at hs
    exact (lt_irrefl _) hs
  obtain ⟨y,hy,hu⟩ := rounded_cut hn hw hz hs.le
  refine ⟨⟨y,hy,?_⟩,hw⟩
  rw [point,center_next hn,basis_next hn,←Matrix.mulVec_mulVec,hu,Matrix.mulVec_add,point]
  abel

theorem smaller (hn : 0 < n) (hd : 0 < E.basis.det) (hw : E.normal a ≠ 0) :
    0 < (E.next a).basis.det ∧
      (E.next a).basis.det ≤ E.basis.det * (1 - 1/(rate n : ℝ)) := by
  obtain ⟨hp,hu⟩ := progress hn hw
  rw [basis_next hn,Matrix.det_mul]
  exact ⟨mul_pos hd hp,mul_le_mul_of_nonneg_left hu hd.le⟩

end Frame
end
end BasisSampling.Geometry.Ellipsoid

-- EllipsoidBox
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

def block (u : Fin n → ℝ) (δ : ℝ) := Set.Icc u (fun i => u i + δ)

lemma block_volume (u : Fin n → ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    (volume (block u δ)).toReal = δ^n := by
  have he : u ≤ (fun i => u i + δ) := fun i => le_add_of_nonneg_right hd
  rw [block,Real.volume_Icc_pi_toReal he]
  simp

lemma ball_inside : ball n ⊆ block (-1) 2 := by
  intro z hz
  constructor
  · intro i
    exact (abs_le.mp (coordinate hz i)).1
  · intro i
    simp only [Pi.neg_apply,Pi.one_apply]
    linarith [(abs_le.mp (coordinate hz i)).2]

theorem volume_bound {E : Frame n} {u : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : block u δ ⊆ E.region) (he : 0 ≤ E.basis.det) :
    δ^n ≤ E.basis.det * 2^n := by
  let A := E.basis.mulVec '' block (-1) 2
  have hh : block u δ ⊆ (fun x => x + (-E.center)) ⁻¹' A := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := h hx
    refine ⟨z,ball_inside hz,?_⟩
    unfold Frame.point
    dsimp only
    rw [add_comm E.center,add_neg_cancel_right]
  have hm := measure_mono (μ:=volume) hh
  have ha : volume A = ENNReal.ofReal |E.basis.det| * volume (block (-1 : Fin n → ℝ) 2) := by
    rw [←LinearMap.det_toLin']
    exact Measure.addHaar_image_linearMap volume (Matrix.toLin' E.basis) _
  rw [measure_preimage_add_right,ha] at hm
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (show volume (block (-1 : Fin n → ℝ) 2) ≠ ⊤ from isCompact_Icc.measure_ne_top)) hm
  rw [block_volume u hδ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg he,block_volume _ (by norm_num)] at hu
  exact hu

def rounds (n B : ℕ) := rate n * ((B+n+1)*n+1)
def ratio (n : ℕ) : ℝ := 1 - 1/(rate n : ℝ)

lemma rate_ge (hn : 0 < n) : (1:ℝ) ≤ rate n := by
  exact_mod_cast (show 0 < rate n by unfold rate; positivity)

lemma ratio_nn (hn : 0 < n) : 0 ≤ ratio n :=
  sub_nonneg.mpr (div_le_self zero_le_one (rate_ge hn))

lemma converge (hn : 0 < n) (k : ℕ) :
    ratio n ^ (rate n*k) ≤ 1/(2:ℝ)^k := by
  have hr : 0 < (rate n:ℝ) := lt_of_lt_of_le zero_lt_one (rate_ge hn)
  have he : ratio n ≤ Real.exp (-(1/(rate n:ℝ))) := by
    rw [ratio,sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have hu := pow_le_pow_left₀ (ratio_nn hn) he (rate n*k)
  rw [←Real.exp_nat_mul,Nat.cast_mul,show (rate n:ℝ) * k * -(1/(rate n:ℝ)) = -(k:ℝ)
    by field_simp,Real.exp_neg,←one_div] at hu
  exact hu.trans (one_div_le_one_div_of_le (by positivity) (by
    simpa only [←Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) k))

end
end BasisSampling.Geometry.Ellipsoid

-- SeparationOracle
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
open Walk

lemma too_small (hn : 0 < n) (B : ℕ) :
    (n:ℝ)^n * ratio n ^ rounds n B * 2^n < dyad B ^ n := by
  let k := (B+n+1)*n
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have he := converge hn (k+1)
  have h : (0:ℝ) < 2^k := by positivity
  calc
    _ ≤ ((2:ℝ)^n)^n * (1/2^(k+1)) * 2^n := by
      unfold rounds
      have hq := ratio_nn hn
      gcongr
    _ = dyad B ^ n / 2 := by
      rw [show k = (B+n+1)*n from rfl,Nat.add_mul,Nat.add_mul,Nat.one_mul,
        pow_succ,pow_add,pow_add,dyad,div_pow,one_pow,pow_mul,pow_mul]
      field_simp
    _ < _ := half_lt_self (pow_pos (dyad_pos _) _)

def run (oracle : Frame n → Fin n → ℤ) : ℕ → Frame n
  | 0 => Frame.start n
  | k+1 => let E := run oracle k; E.next (oracle E)

lemma run_positive (hn : 0 < n) (oracle : Frame n → Fin n → ℤ) (k : ℕ) :
    0 < (run oracle k).d := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (factor_pos hn)

theorem stop (hn : 0 < n) (oracle : Frame n → Fin n → ℤ) (good : Frame n → Prop)
    (u : Fin n → ℝ) (B : ℕ) (hu : block u (dyad B) ⊆ Set.Icc (0 : Fin n → ℝ) 1)
    (hcut : ∀ E, 0 < E.d → ¬good E → ∀ x ∈ block u (dyad B),
      vector (oracle E) ⬝ᵥ x < vector (oracle E) ⬝ᵥ E.center) :
    ∃ k < rounds n B, good (run oracle k) := by
  by_contra! h
  have hm (k : ℕ) (hk : k ≤ rounds n B) :
      block u (dyad B) ⊆ (run oracle k).region ∧
      0 < (run oracle k).basis.det ∧
      (run oracle k).basis.det ≤ (n:ℝ)^n * ratio n^k := by
    induction k with
    | zero =>
      rw [run,Frame.start_det,pow_zero,mul_one]
      exact ⟨fun _ hx => Frame.start_covers hn (hu hx),by positivity,le_rfl⟩
    | succ k ih =>
      obtain ⟨hs,hp,hb⟩ := ih (by omega)
      have hh := hcut _ (run_positive hn oracle k) (h k hk)
      have hy : u ∈ block u (dyad B) :=
        ⟨le_rfl,fun _ => le_add_of_nonneg_right (dyad_pos B).le⟩
      have hw := (Frame.keep hn (hs hy) (hh _ hy)).2
      obtain ⟨hp',hh'⟩ := Frame.smaller hn hp hw
      refine ⟨fun x hx => (Frame.keep hn (hs hx) (hh _ hx)).1,hp',hh'.trans ?_⟩
      rw [pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (ratio_nn hn)
  obtain ⟨hu',hp,hb⟩ := hm _ le_rfl
  have hh := volume_bound (dyad_pos B).le hu' hp.le
  exact (too_small hn B).not_ge (hh.trans (mul_le_mul_of_nonneg_right hb (by positivity)))

end
end BasisSampling.Geometry.Ellipsoid

-- GreedyNormal
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

def Sub (f : Subsets n → ℤ) := Submodular (fun S => (f S:ℝ))
def gradient (f : Subsets n → ℤ) (σ : Order n) (i : Fin n) :=
  f (pre σ ((σ i).val+1)) - f (pre σ (σ i).val)

lemma diminishing (hf : Sub f) {i : Fin n} {S T : Subsets n}
    (hs : S ⊆ T) (hi : i ∉ T) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  have ha : insert i S ∪ T = insert i T := by
    ext j
    simp only [mem_union,mem_insert]
    exact ⟨fun h => h.elim (fun h => h.imp_right (@hs j)) Or.inr,fun h => h.imp_left Or.inl⟩
  have hb : insert i S ∩ T = S := by
    ext j
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl|h,hj⟩
      · contradiction
      · exact h
    · exact fun h => ⟨Or.inr h,hs h⟩
  have hh := hf (insert i S) T
  simp only [ha,hb] at hh
  have h : f (insert i T) + f S ≤ f (insert i S) + f T := by exact_mod_cast hh
  omega

lemma sum_lower (hf : Sub f) (σ : Order n) (S : Subsets n) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ S ∩ pre σ k, gradient f σ i ≤ f (S ∩ pre σ k) - f ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j : Fin n := σ.symm ⟨k,hk⟩
    have hj : (σ j).val = k := by simp [j]
    have he := pre_step σ j
    rw [hj] at he
    have hh := ih (by omega)
    rw [he]
    by_cases h : j ∈ S
    · have hS : S ∩ insert j (pre σ k) = insert j (S ∩ pre σ k) := by
        ext i
        by_cases hi : i = j <;> simp [hi,h]
      have h0 : j ∉ pre σ k := by simp [hj]
      rw [hS,sum_insert (by simp [h0]),gradient,hj,he]
      have ha := diminishing hf (inter_subset_right (s₁:=S)) h0
      omega
    · have hS : S ∩ insert j (pre σ k) = S ∩ pre σ k := by
        ext i
        by_cases hi : i = j <;> simp [hi,h]
      rwa [hS]

lemma support (hf : Sub f) (σ : Order n) (S : Subsets n) :
    vector (gradient f σ) ⬝ᵥ Polar.mark S ≤ (f S:ℝ) - f ∅ := by
  have hu := sum_lower hf σ S n le_rfl
  rw [pre_all,inter_univ] at hu
  simp only [dotProduct,vector,Polar.mark,mul_ite,mul_one,mul_zero,←sum_filter,
    filter_mem_eq_inter,univ_inter]
  exact_mod_cast hu

lemma gradient_prefix (f : Subsets n → ℤ) (σ : Order n) (k : ℕ) (hk : k ≤ n) :
    prefixSum σ (vector (gradient f σ)) k = (f (pre σ k):ℝ) - f ∅ := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    have hh := Polar.increment σ (vector (gradient f σ)) ⟨k,hk⟩
    simp only [vector,gradient,Equiv.apply_symm_apply,Int.cast_sub] at hh
    specialize ih (by omega)
    linarith

end
end BasisSampling.Program.Minimize

-- PrefixSeparation
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

def arrange (E : Frame n) : Order n := (Tuple.sort fun i => -E.b i).symm

lemma descending (E : Frame n) : Antitone (E.center ∘ (arrange E).symm) := by
  intro i j hij
  have hh := Tuple.monotone_sort (fun k => -E.b k) hij
  let σ := arrange E
  have he : E.b (σ.symm j) ≤ E.b (σ.symm i) := neg_le_neg_iff.mp hh
  change (E.d:ℝ)⁻¹ * (E.b (σ.symm j):ℝ) ≤ (E.d:ℝ)⁻¹ * (E.b (σ.symm i):ℝ)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

lemma gaps_nn (E : Frame n) (hl : 0 ≤ E.center) (k : ℕ) :
    0 ≤ diff (arrange E) E.center k := by
  rw [diff,sub_nonneg,pos,pos]
  split <;> split
  · exact descending E (show (⟨k-1,by assumption⟩ : Fin n) ≤ ⟨k,by assumption⟩ from
      Fin.mk_le_mk.mpr (by omega))
  · omega
  · exact hl _
  · exact le_rfl

lemma sum_gaps (σ : Order n) (x : Score n) (hx : x ≤ 1) :
    ∑ k ∈ range (n+1), diff σ x k ≤ 1 := by
  have h : ∑ k ∈ range n, diff σ x (k+1) = pos σ x 0 - pos σ x n := by
    simpa [diff] using sum_range_sub' (pos σ x) n
  rw [sum_range_succ',h]
  simp only [diff,Nat.zero_sub,sub_self,add_zero,pos,dif_neg (lt_irrefl n),sub_zero]
  split
  · exact hx _
  · norm_num

lemma center_bound (f : Subsets n → ℤ) (E : Frame n)
    (hx : E.center ∈ Set.Icc (0 : Fin n → ℝ) 1) {b : ℤ}
    (h : ∀ k ≤ n, b ≤ f (pre (arrange E) k)) :
    (b:ℝ) - f ∅ ≤ vector (gradient f (arrange E)) ⬝ᵥ E.center := by
  let σ := arrange E
  have h0 : (b:ℝ) - f ∅ ≤ 0 := by
    have hh := h 0 (Nat.zero_le _)
    rw [pre_zero] at hh
    exact sub_nonpos.mpr (by exact_mod_cast hh)
  change _ ≤ pairing (vector (gradient f σ)) E.center
  rw [by_parts σ]
  apply le_trans (b:=(b-f ∅:ℝ) * ∑ k ∈ range (n+1), diff σ E.center k)
  · nlinarith only [h0,sum_gaps σ _ hx.2]
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have he : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [gradient_prefix _ _ _ he]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast h k he) le_rfl) (gaps_nn E hx.1 k)

theorem gap (hf : Sub f) (E : Frame n) (hx : E.center ∈ Set.Icc (0 : Fin n → ℝ) 1)
    (S : Subsets n) (hh : ∀ k ≤ n, f S < f (pre (arrange E) k)) :
    vector (gradient f (arrange E)) ⬝ᵥ Polar.mark S + 1 ≤
      vector (gradient f (arrange E)) ⬝ᵥ E.center := by
  have hu := center_bound f E hx (b:=f S+1) (fun k hk => hh k hk)
  push_cast at hu
  linarith only [hu,support hf (arrange E) S]

end
end BasisSampling.Program.Minimize

-- SurvivingBox
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
open Walk

def Size (f : Subsets n → ℤ) (B : ℕ) := ∀ S, |(f S:ℝ)| ≤ 2^B
def scale (n B : ℕ) := n+B+2
def corner (S : Subsets n) (B : ℕ) (i : Fin n) :=
  if i ∈ S then 1-dyad (scale n B) else 0

lemma corner_inside (S : Subsets n) (B : ℕ) :
    block (corner S B) (dyad (scale n B)) ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
  intro x hx
  constructor
  · intro i
    apply le_trans _ (hx.1 i)
    simp only [corner,Pi.zero_apply]
    split
    · exact sub_nonneg.mpr (dyad_le _)
    · exact le_rfl
  · intro i
    apply le_trans (hx.2 i)
    simp only [corner,Pi.one_apply]
    split
    · linarith
    · simpa using dyad_le (scale n B)

lemma corner_close {S : Subsets n} {B : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ block (corner S B) (dyad (scale n B))) (i : Fin n) :
    |x i - Polar.mark S i| ≤ dyad (scale n B) := by
  have hl := hx.1 i
  have hu := hx.2 i
  have hp := dyad_pos (scale n B)
  by_cases h : i ∈ S <;> simp only [corner,Polar.mark,h,if_true,if_false] at hl hu ⊢ <;>
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma gradient_size {B : ℕ} (h : Size f B) (σ : Order n) (i : Fin n) :
    |vector (gradient f σ) i| ≤ 2 * 2^B := by
  rw [vector,gradient,Int.cast_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

lemma small_total (n B : ℕ) : (n:ℝ) * (2*2^B*dyad (scale n B)) ≤ 1/2 := by
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  apply (mul_le_mul_of_nonneg_right hn (by have := dyad_pos (scale n B); positivity :
    (0:ℝ) ≤ 2 * 2^B * dyad (scale n B))).trans
  rw [dyad,scale,pow_add,pow_add]
  field_simp
  norm_num

lemma spread {B : ℕ} (h : Size f B) (σ : Order n) {S : Subsets n} {x : Fin n → ℝ}
    (hx : x ∈ block (corner S B) (dyad (scale n B))) :
    vector (gradient f σ) ⬝ᵥ x ≤ vector (gradient f σ) ⬝ᵥ Polar.mark S + 1/2 := by
  rw [add_comm,←sub_le_iff_le_add,←dotProduct_sub]
  have hu (i : Fin n) : vector (gradient f σ) i * (x-Polar.mark S) i ≤
      2*2^B*dyad (scale n B) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul (gradient_size h _ _) (corner_close hx _) (abs_nonneg _) (by positivity)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he.trans (small_total n B)

end
end BasisSampling.Program.Minimize

-- SubsetOracle
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
open Walk

def outside (E : Frame n) :=
  Finset.univ.filter (fun i => E.b i < 0 ∨ (E.d:ℤ) < E.b i)

def coordinateCut (E : Frame n) (i j : Fin n) : ℤ :=
  if j = i then (if E.b i < 0 then -1 else 1) else 0

def oracle (f : Subsets n → ℤ) (E : Frame n) : Fin n → ℤ :=
  if h : (outside E).Nonempty then coordinateCut E ((outside E).min' h)
  else gradient f (arrange E)

lemma center_coord (E : Frame n) (i : Fin n) :
    E.center i = (E.b i:ℝ) / E.d := by
  simp [Frame.center,vector,div_eq_inv_mul]

lemma feasible (E : Frame n) (hd : 0 < E.d) (h : ¬(outside E).Nonempty) :
    E.center ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  have hh (i : Fin n) : 0 ≤ E.b i ∧ E.b i ≤ E.d := by
    have hu : i ∉ outside E := fun hi => h ⟨i,hi⟩
    simpa [outside] using hu
  constructor
  · intro i
    rw [Pi.zero_apply,center_coord]
    exact div_nonneg (show (0:ℝ) ≤ (E.b i:ℝ) from by exact_mod_cast (hh i).1) (by positivity)
  · intro i
    rw [center_coord]
    exact (div_le_one (by positivity : 0 < (E.d:ℝ))).mpr (by exact_mod_cast (hh i).2)

lemma coordinate_value (E : Frame n) (i : Fin n) (x : Fin n → ℝ) :
    vector (coordinateCut E i) ⬝ᵥ x = if E.b i < 0 then -x i else x i := by
  by_cases h : E.b i < 0 <;> simp [vector,dotProduct,coordinateCut,h,ite_mul]

lemma outside_separates (E : Frame n) (hd : 0 < E.d) {i : Fin n} (hi : i ∈ outside E)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    vector (coordinateCut E i) ⬝ᵥ x < vector (coordinateCut E i) ⬝ᵥ E.center := by
  rw [coordinate_value,coordinate_value,center_coord]
  by_cases h : E.b i < 0
  · rw [if_pos h,if_pos h,neg_lt_neg_iff]
    exact (div_neg_of_neg_of_pos (by exact_mod_cast h) (by positivity)).trans_le (hx.1 i)
  · have hh := (mem_filter.mp hi).2.resolve_left h
    rw [if_neg h,if_neg h]
    exact lt_of_le_of_lt (hx.2 i) ((one_lt_div (by positivity : 0 < (E.d:ℝ))).mpr
      (by exact_mod_cast hh))

lemma separates (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n)
    (E : Frame n) (hd : 0 < E.d) (hh : ∀ k ≤ n, f S < f (pre (arrange E) k))
    (x : Fin n → ℝ) (hx : x ∈ block (corner S B) (dyad (scale n B))) :
    vector (oracle f E) ⬝ᵥ x < vector (oracle f E) ⬝ᵥ E.center := by
  unfold oracle
  split
  · exact outside_separates E hd (Finset.min'_mem _ _) (corner_inside _ _ hx)
  · rename_i h
    have hu := gap hf E (feasible E hd h) S hh
    have hv := spread hB (arrange E) hx
    linarith

theorem hits (hn : 0 < n) (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    ∃ k < rounds n (scale n B), ∃ j ≤ n, f (pre (arrange (run (oracle f) k)) j) ≤ f S := by
  refine stop hn (oracle f) (fun E => ∃ j ≤ n, f (pre (arrange E) j) ≤ f S)
    (corner S B) (scale n B) (corner_inside S B) ?_
  intro E hd hh
  push Not at hh
  exact separates hf hB S E hd hh

end
end BasisSampling.Program.Minimize

-- Minimum
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

def better (f : Subsets n → ℤ) (S T : Subsets n) :=
  if f S ≤ f T then S else T

lemma eval_better (f : Subsets n → ℤ) (S T : Subsets n) :
    f (better f S T) = min (f S) (f T) := by
  simp only [better,apply_ite f,min_def]

def scan (f : Subsets n → ℤ) (σ : Order n) : ℕ → Subsets n
  | 0 => ∅
  | j+1 => better f (scan f σ j) (pre σ (j+1))

lemma scan_le (f : Subsets n → ℤ) (σ : Order n) {i j : ℕ} (h : i ≤ j) :
    f (scan f σ j) ≤ f (pre σ i) := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero h; simp [this,scan]
  | succ j ih =>
    rw [scan,eval_better f]
    rcases Nat.eq_or_lt_of_le h with he|hl
    · rw [he]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (Nat.le_of_lt_succ hl))

def optimize (f : Subsets n → ℤ) : ℕ → Frame n × Subsets n
  | 0 => (Frame.start n,∅)
  | k+1 =>
    let z := optimize f k
    (z.1.next (oracle f z.1),better f z.2 (scan f (arrange z.1) n))

lemma first (f : Subsets n → ℤ) (k : ℕ) :
    (optimize f k).1 = run (oracle f) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [optimize,run,ih]

lemma best_le (f : Subsets n → ℤ) {k l j : ℕ} (h : k < l) (hj : j ≤ n) :
    f (optimize f l).2 ≤ f (pre (arrange (run (oracle f) k)) j) := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp only [optimize,eval_better f,first]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|hl
    · subst k
      exact (min_le_right _ _).trans (scan_le _ _ hj)
    · exact (min_le_left _ _).trans (ih hl)

def solve (f : Subsets n → ℤ) (B : ℕ) :=
  (optimize f (rounds n (scale n B))).2

theorem minimum (hn : 0 < n) (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    f (solve f B) ≤ f S := by
  obtain ⟨k,hk,j,hj,h⟩ := hits hn hf hB S
  exact (best_le _ hk hj).trans h

end
end BasisSampling.Program.Minimize

-- StateBounds
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
open Finset

def entry (n : ℕ) := (precision n ^ 2 + 4) * (inner n + precision n ^ 2)

def growth (n : ℕ) := factor n + stride n * n * precision n + n * entry n

lemma rank_bound (w : Fin n → ℤ) (i j : Fin n) :
    |rankOne w i j| ≤ (entry n : ℤ) := by
  simp only [rankOne,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,
    smul_eq_mul,entry]
  push_cast
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (precision n:ℤ)^2 + 4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.one_apply]
    split <;> simp
  · rw [abs_mul,pow_two]
    exact mul_le_mul (coarse_bound w i) (coarse_bound w j) (abs_nonneg _) (by positivity)

lemma sum_bound {S T : ℕ} {u v : Fin n → ℤ}
    (hu : ∀ i, |u i| ≤ (S : ℤ)) (hv : ∀ i, |v i| ≤ (T : ℤ)) :
    |∑ i, u i * v i| ≤ ((n*S*T : ℕ) : ℤ) := by
  have hh (i : Fin n) (_ : i ∈ Finset.univ) : |u i * v i| ≤ (S:ℤ)*T := by
    rw [abs_mul]
    exact mul_le_mul (hu i) (hv i) (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  simp [mul_assoc]

namespace Frame

def Within (E : Frame n) (S : ℕ) :=
  E.d ≤ S ∧ (∀ i, |E.b i| ≤ (S:ℤ)) ∧ ∀ i j, |E.A i j| ≤ (S:ℤ)

lemma start_within (n : ℕ) : Within (start n) (n+1) := by
  refine ⟨by simp [start],by simp [start]; intros; positivity,?_⟩
  intro i j
  simp only [start,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp
  positivity

lemma next_within {E : Frame n} {S : ℕ} (h : Within E S) (a : Fin n → ℤ) :
    Within (E.next a) (S * growth n) := by
  refine ⟨Nat.mul_le_mul h.1 (by unfold growth; omega),?_,?_⟩
  · intro i
    let w := E.normal a
    have hu := sum_bound (h.2.2 i) (coarse_bound w)
    change |(factor n:ℤ) * E.b i - (stride n:ℤ) * (∑ j, E.A i j * coarse w j)| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,Int.abs_natCast,Int.abs_natCast]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.2.1 i) (by positivity : (0:ℤ) ≤ factor n))
      (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℤ) ≤ stride n))).trans ?_
    unfold growth
    push_cast
    rw [mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · intro i j
    simp only [next,Matrix.mul_apply]
    refine (sum_bound (h.2.2 i) (fun k => rank_bound (E.normal a) k j)).trans ?_
    norm_cast
    unfold growth
    rw [mul_add]
    exact le_add_of_nonneg_of_le (Nat.zero_le _) (le_of_eq (by ring))

end Frame
end
end BasisSampling.Geometry.Ellipsoid

-- StateBits
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
open _root_.BasisSampling.Geometry.Ellipsoid.Frame

def stateBits (n k : ℕ) := n + 1 + growth n * k

lemma within_mono {E : Frame n} {S T : ℕ} (h : Within E S) (hle : S ≤ T) :
    Within E T := by
  have hc : (S:ℤ) ≤ T := by exact_mod_cast hle
  exact ⟨h.1.trans hle,fun i => (h.2.1 i).trans hc,fun i j => (h.2.2 i j).trans hc⟩

theorem state_bound (o : Frame n → Fin n → ℤ) (k : ℕ) :
    Within (run o k) (2^stateBits n k) := by
  have h : Within (run o k) ((n+1)*growth n ^ k) := by
    induction k with
    | zero => rw [run,pow_zero,mul_one]; exact start_within n
    | succ k ih => rw [run,pow_succ,←mul_assoc]; exact next_within ih _
  refine within_mono h ?_
  rw [stateBits,pow_add,pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

lemma normal_bound (o : Frame n → Fin n → ℤ) (k B : ℕ)
    (a : Fin n → ℤ) (ha : ∀ i, |a i| ≤ (2:ℤ)^B) (j : Fin n) :
    |(run o k).normal a j| ≤ (2:ℤ)^(n+B+stateBits n k) := by
  have h (i : Fin n) : |a i| ≤ ((2^B:ℕ):ℤ) := by simpa using ha i
  have hu := sum_bound h (fun i => (state_bound o k).2.2 i j)
  refine hu.trans ?_
  norm_cast
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl) le_rfl

end
end BasisSampling.Geometry.Ellipsoid

open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

lemma oracle_bound {B : ℕ} (hb : Size f B) (E : Frame n) (i : Fin n) :
    |oracle f E i| ≤ (2:ℤ)^(B+1) := by
  have hu (S : Subsets n) : |f S| ≤ (2:ℤ)^B := by exact_mod_cast hb S
  unfold oracle
  split
  · have hh : (1:ℤ) ≤ 2^(B+1) := one_le_pow₀ (by decide)
    unfold coordinateCut
    split <;> try split
    all_goals simp <;> omega
  · unfold gradient
    rw [pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (hu _) (hu _))

theorem query_bound {B : ℕ} (hb : Size f B) (k : ℕ) (j : Fin n) :
    let E := run (oracle f) k
    |E.normal (oracle f E) j| ≤ (2:ℤ)^(n+(B+1)+stateBits n k) :=
  normal_bound _ _ (B+1) _ (oracle_bound hb _) _

end
end BasisSampling.Program.Minimize

-- CachedMinimum
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

structure Stored (n : ℕ) where
  b : Vector ℤ n
  A : Vector (Vector ℤ n) n
  d : ℕ

def freeze (E : Frame n) : Stored n :=
  ⟨Vector.ofFn E.b,Vector.ofFn (fun i => Vector.ofFn (E.A i)),E.d⟩

def thaw (z : Stored n) : Frame n :=
  ⟨(fun i => z.b[i.val]),Matrix.of (fun i j => z.A[i.val][j.val]),z.d⟩

@[simp] lemma thaw_freeze (E : Frame n) : thaw (freeze E) = E := by
  simp only [thaw,freeze,Vector.getElem_ofFn,Fin.eta]
  rfl

def advance (f : Subsets n → ℤ) (z : Stored n × Subsets n) : Stored n × Subsets n :=
  let E := thaw z.1
  let a := Vector.ofFn (oracle f E)
  (freeze (E.next fun i => a[i.val]),better f z.2 (scan f (arrange E) n))

def iterate (f : Subsets n → ℤ) : ℕ → Stored n × Subsets n → Stored n × Subsets n
  | 0, z => z
  | k+1, z => iterate f k (advance f z)

def save (z : Frame n × Subsets n) := (freeze z.1,z.2)

theorem iterate_eq (f : Subsets n → ℤ) (k l : ℕ) :
    iterate f k (save (optimize f l)) = save (optimize f (l+k)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [iterate,show advance f (save (optimize f l)) = save (optimize f (l+1)) by
      simp only [advance,optimize,save,thaw_freeze,Vector.getElem_ofFn,Fin.eta],ih]
    rw [show l+1+k = l+k.succ by omega]

def minimize (f : Subsets n → ℤ) (B : ℕ) :=
  (iterate f (rounds n (scale n B)) (freeze (Frame.start n),∅)).2

theorem minimize_le (hn : 0 < n) (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    f (minimize f B) ≤ f S := by
  have hh := iterate_eq f (rounds n (scale n B)) 0
  rw [zero_add] at hh
  unfold minimize
  rw [show (freeze (Frame.start n),(∅:Subsets n)) = save (optimize f 0) from rfl,hh]
  exact minimum hn hf hB S

end
end BasisSampling.Program.Minimize

-- QueryRank
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}

def Agrees (O : Subsets n → Bool) (I : Subsets n → Prop) :=
  ∀ S, O S = true ↔ I S

def extendList (O : Subsets n → Bool) (S : Subsets n) : List (Fin n) → Subsets n
  | [] => ∅
  | i::l =>
    let A := extendList O S l
    if i ∈ S ∧ O (insert i A) = true then insert i A else A

lemma extendList_best (hm : matroid I) (ho : Agrees O I)
    (S : Subsets n) (l : List (Fin n)) (hl : l.Nodup) :
    Best I (l.toFinset ∩ S) (extendList O S l) := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil,empty_inter,extendList]
    exact best_of_max hm (empty_subset _) hm.1 (by simp)
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have h := ih hl'
    have hne : i ∉ l.toFinset ∩ S := by simp [hi]
    rw [List.toFinset_cons,extendList]
    by_cases hs : i ∈ S
    · have he : insert i l.toFinset ∩ S = insert i (l.toFinset ∩ S) := by
        ext j
        by_cases hj : j = i <;> simp [hj,hs]
      rw [he]
      split
      · rename_i hyes
        exact h.augment hm i hne ((ho _).mp hyes.2)
      · rename_i hno
        exact h.skip hm i (fun hI => hno ⟨hs,(ho _).mpr hI⟩)
    · have he : insert i l.toFinset ∩ S = l.toFinset ∩ S := by
        ext j
        by_cases hj : j = i <;> simp [hj,hs]
      simpa only [he,hs,false_and,if_false] using h

def rankQuery (O : Subsets n → Bool) (S : Subsets n) :=
  (extendList O S (List.finRange n)).card

lemma rank_eq (hm : matroid I) (ho : Agrees O I) (S : Subsets n) :
    rankQuery O S = rk I S := by
  have hh := extendList_best hm ho S (List.finRange n) (List.nodup_finRange n)
  have he : (List.finRange n).toFinset = univ := by ext; simp
  rw [he,univ_inter] at hh
  exact hh.eq.symm

def scaled (p : Fin n → ℚ) (i : Fin n) : ℤ :=
  ((Program.denom p / (p i).den : ℕ):ℤ) * (p i).num

lemma scaled_eq (p : Fin n → ℚ) (i : Fin n) :
    (scaled p i:ℝ) = (Program.denom p:ℝ) * (p i:ℝ) := by
  have hd : (0:ℝ) < (p i).den := by exact_mod_cast (p i).den_pos
  rw [scaled,Rat.cast_def,Int.cast_mul,Int.cast_natCast,Nat.cast_div (one_denom p i) hd.ne']
  ring

def slackZ (O : Subsets n → Bool) (p : Fin n → ℚ) (S : Subsets n) : ℤ :=
  (Program.denom p:ℤ)*rankQuery O S - ∑ i ∈ S, scaled p i

lemma slackZ_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (S : Subsets n) :
    (slackZ O p S:ℝ) = (Program.denom p:ℝ) * slack I p S := by
  simp [slackZ,slack,rank_eq hm ho,scaled_eq,mul_sub,mul_sum]

end
end BasisSampling.Program.Minimize

-- ComputeForced
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}

lemma scaled_sub {g : Subsets n → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Submodular g) (he : ∀ S, (f S:ℝ) = a * g S) : Sub f := by
  intro S T
  simp only [he,←mul_add]
  exact mul_le_mul_of_nonneg_left (hg _ _) ha.le

lemma scaled_min {g : Subsets n → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Submodular g) (he : ∀ S, (f S:ℝ) = a * g S)
    (hn : 0 < n) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    g (minimize f B) ≤ g S := by
  have hh : (f (minimize f B):ℝ) ≤ (f S:ℝ) := by
    exact_mod_cast minimize_le hn (scaled_sub ha hg he) hB S
  rw [he,he] at hh
  exact (mul_le_mul_iff_right₀ ha).mp hh

def forceZ (O : Subsets n → Bool) (p : Fin n → ℚ) (i j : Fin n) (S : Subsets n) : ℤ :=
  slackZ O p S + (Program.denom p:ℤ)*((if i ∈ S then 0 else 1) + (if j ∈ S then 1 else 0))

lemma forceZ_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ)
    (i j : Fin n) (S : Subsets n) :
    (forceZ O p i j S:ℝ) = (Program.denom p:ℝ) * forceTest I p i j S := by
  unfold forceZ forceTest Polar.mark
  rw [Int.cast_add,slackZ_eq hm ho]
  split_ifs <;> push_cast <;> ring

lemma denom_budget (p : Fin n → ℚ) : (Program.denom p:ℝ) ≤ 2^N p := by
  exact_mod_cast (denom_le p).trans (Nat.pow_le_pow_right (by decide)
    (show (encode p).length ≤ N p by unfold N; omega))

lemma dim_budget (p : Fin n → ℚ) : (n:ℝ) + 2 ≤ 2^N p := by
  have h : n+2 ≤ N p := by unfold N; omega
  exact_mod_cast h.trans Nat.lt_two_pow_self.le

lemma forceZ_size (hm : matroid I) (ho : Agrees O I) (hp : Promised I p) (i j : Fin n) :
    Size (forceZ O p i j) (2*N p) := by
  intro S
  rw [forceZ_eq hm ho,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ)),
    two_mul,pow_add]
  apply mul_le_mul (denom_budget p) _ (abs_nonneg _) (by positivity)
  have hlo := slack_nonneg hm hp S
  have hhi := slack_le hp S
  have hu := dim_budget p
  apply abs_le.mpr
  unfold forceTest Polar.mark
  split_ifs <;> constructor <;> linarith

def forced (O : Subsets n → Bool) (p : Fin n → ℚ) (i : Fin n) : Subsets n :=
  univ.filter (fun j => 0 < forceZ O p i j (minimize (forceZ O p i j) (2*N p)))

theorem forced_eq (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (i : Fin n) : forced O p i = requiresSet I p i := by
  ext j
  have hd : (0:ℝ) < Program.denom p := by exact_mod_cast denom_pos p
  let M := minimize (forceZ O p i j) (2*N p)
  have hu : ∀ S, forceTest I p i j M ≤ forceTest I p i j S :=
    scaled_min hd (submodular_force hm p i j) (forceZ_eq hm ho p i j)
      hn (forceZ_size hm ho hp i j)
  rw [force_oracle hm hp i j M hu]
  simp only [forced,mem_filter,mem_univ,true_and]
  change 0 < forceZ O p i j M ↔ _
  rw [← Int.cast_pos (R:=ℝ),forceZ_eq hm ho,mul_pos_iff_of_pos_left hd]

end
end BasisSampling.Program.Minimize

-- ComputeOrder
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}

def label (M : Fin n → Subsets n) (i : Fin n) : ℕ :=
  let c := univ.filter (fun j => M j = M i)
  (M i).card * n + (c.min' ⟨i,by simp [c]⟩).val

def orderOf (O : Subsets n → Bool) (p : Fin n → ℚ) : Order n :=
  let a := Vector.ofFn (forced O p)
  (Tuple.sort (label (fun i => a[i.val]))).symm

lemma label_key (I : Subsets n → Prop) (p : Fin n → ℚ) :
    label (requiresSet I p) = key I p := by
  funext i
  unfold label key rep sameSet
  rfl

lemma order_eq (hn : 0 < n) (hm : matroid I) (ho : Agrees O I) (hp : Promised I p) :
    orderOf O p = chainOrder I p := by
  simp only [orderOf,Vector.getElem_ofFn,Fin.eta,forced_eq hn hm ho hp,label_key,chainOrder]

theorem order_maximal (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) : MaxChain I p (orderOf O p) := by
  rw [order_eq hn hm ho hp]
  exact maximal_order hm hp

end
end BasisSampling.Program.Minimize

-- DetDerivative
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev PMat (ι : Type) := Matrix ι ι ℤ[X]
abbrev ZMat (ι : Type) := Matrix ι ι ℤ

lemma replace_prod (A : PMat ι) (σ : Equiv.Perm ι) (j : ι) :
    (∏ i, (A.updateCol j (fun k => derivative (A k j))) (σ i) i) =
    (∏ i ∈ univ.erase j, A (σ i) i) * derivative (A (σ j) j) := by
  rw [← prod_erase_mul _ _ (mem_univ j),Matrix.updateCol_apply,if_pos rfl]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_apply,if_neg (mem_erase.mp hi).1]

lemma columns (A : PMat ι) :
    derivative A.det = ∑ j, (A.updateCol j (fun k => derivative (A k j))).det := by
  simp only [Matrix.det_apply,Units.smul_def,map_sum,map_zsmul,derivative_prod_finset,
    Finset.smul_sum,replace_prod]
  rw [sum_comm]

def pencil (M : ZMat ι) : PMat ι := 1 - (X:ℤ[X]) • M.map C

omit [Fintype ι] in
lemma pencil_diff (M : ZMat ι) (j : ι) :
    (fun k => derivative (pencil M k j)) = -(M.map C).col j := by
  funext k
  by_cases hk : k = j <;> simp [pencil,Matrix.col,hk]

lemma jacobi (M : ZMat ι) :
    derivative M.charpolyRev = -((pencil M).adjugate * M.map C).trace := by
  change derivative (pencil M).det = _
  rw [columns,Matrix.trace,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pencil_diff,← Matrix.cramer_apply,map_neg,Pi.neg_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

end
end BasisSampling.Program.Determinant

-- DetCoefficients
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def layer (A : PMat ι) (k : ℕ) : ZMat ι := Matrix.of fun i j => (A i j).coeff k

def recordOf (M : ZMat ι) (k : ℕ) := (M.charpolyRev.coeff k, layer (pencil M).adjugate k)

omit [DecidableEq ι] in
lemma multiply_layer (A : PMat ι) (M : ZMat ι) (k : ℕ) :
    layer (A * M.map C) k = layer A k * M := by
  ext i j
  simp only [layer,Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,
    Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C]

omit [DecidableEq ι] in
lemma trace_layer (A : PMat ι) (k : ℕ) : A.trace.coeff k = (layer A k).trace := by
  simp [Matrix.trace,layer]

lemma trace_step (M : ZMat ι) (k : ℕ) :
    (recordOf M (k+1)).1 * ((k:ℤ)+1) = -((recordOf M k).2 * M).trace := by
  have hh := congrArg (fun p : ℤ[X] => p.coeff k) (jacobi M)
  simp only [Polynomial.coeff_derivative,Polynomial.coeff_neg,trace_layer,multiply_layer] at hh
  exact hh

lemma adj_eq (M : ZMat ι) :
    (pencil M).adjugate = M.charpolyRev • (1 : PMat ι) +
      (X:ℤ[X]) • ((pencil M).adjugate * M.map C) := by
  have hh := Matrix.adjugate_mul (pencil M)
  rw [show (pencil M).adjugate * pencil M =
      (pencil M).adjugate - (X:ℤ[X]) • ((pencil M).adjugate * M.map C) by
        change (pencil M).adjugate * (1 - (X:ℤ[X]) • M.map C) = _
        rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]] at hh
  exact sub_eq_iff_eq_add.mp hh

lemma adj_entry (M : ZMat ι) (i j : ι) (k : ℕ) :
    ((pencil M).adjugate i j).coeff k = M.charpolyRev.coeff k * (1 : ZMat ι) i j +
      (X * ((pencil M).adjugate * M.map C) i j).coeff k := by
  have hh := congrArg (fun A : PMat ι => (A i j).coeff k) (adj_eq M)
  by_cases h : i = j <;> simpa [Matrix.one_apply,h] using hh

lemma record_start (M : ZMat ι) : recordOf M 0 = (1,1) := by
  have he : M.charpolyRev.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
  refine Prod.ext he ?_
  ext i j
  change ((pencil M).adjugate i j).coeff 0 = _
  rw [adj_entry,he]
  simp

lemma adj_step (M : ZMat ι) (k : ℕ) :
    (recordOf M (k+1)).2 = (recordOf M (k+1)).1 • (1 : ZMat ι) + (recordOf M k).2 * M := by
  change layer (pencil M).adjugate (k+1) =
    M.charpolyRev.coeff (k+1) • (1 : ZMat ι) + layer (pencil M).adjugate k * M
  rw [←multiply_layer]
  ext i j
  simp only [layer,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [adj_entry,coeff_X_mul]

end
end BasisSampling.Program.Determinant

-- DetAlgorithm
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tick (M : ZMat ι) (k : ℕ) (u : ℤ × ZMat ι) : ℤ × ZMat ι :=
  let B := u.2 * M
  let c := (-B.trace) / ((k:ℤ)+1)
  (c,c • (1 : ZMat ι) + B)

def compute (M : ZMat ι) : ℕ → ℤ × ZMat ι
  | 0 => (1,1)
  | k+1 => tick M k (compute M k)

lemma division (M : ZMat ι) (k : ℕ) :
    (-((recordOf M k).2 * M).trace) / ((k:ℤ)+1) = (recordOf M (k+1)).1 := by
  rw [←trace_step,Int.mul_ediv_cancel]
  omega

lemma tick_eq (M : ZMat ι) (k : ℕ) :
    tick M k (recordOf M k) = recordOf M (k+1) := by
  simp only [tick,division,←adj_step]

lemma compute_eq (M : ZMat ι) (k : ℕ) : compute M k = recordOf M k := by
  induction k with
  | zero => rw [record_start]; rfl
  | succ k ih => rw [compute,ih,tick_eq]

def value (M : ZMat ι) : ℤ :=
  (-1) ^ Fintype.card ι * (compute M (Fintype.card ι)).1

theorem value_eq (M : ZMat ι) : value M = M.det := by
  rw [value,compute_eq,Matrix.det_eq_sign_charpoly_coeff]
  change (-1:ℤ) ^ Fintype.card ι * M.charpolyRev.coeff (Fintype.card ι) = _
  rw [←Matrix.reverse_charpoly]
  simp [Polynomial.coeff_reverse,Matrix.charpoly_natDegree_eq_dim]

end
end BasisSampling.Program.Determinant

-- DetGrowth
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Bounded (A : ZMat ι) (S : ℤ) := ∀ i j, |A i j| ≤ S

omit [DecidableEq ι] in
lemma mul_bound {U M : ZMat ι} {S T : ℤ} (hs : 0 ≤ S)
    (hu : Bounded U S) (hm : Bounded M T) :
    Bounded (U * M) (Fintype.card ι * (S*T)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (a : ι) (_ : a ∈ univ) : |U i a * M a j| ≤ S*T := by
    rw [abs_mul]
    exact mul_le_mul (hu i a) (hm a j) (abs_nonneg _) hs
  simpa using sum_le_sum h

omit [DecidableEq ι] in
lemma trace_bound {U : ZMat ι} {T : ℤ} (hu : Bounded U T) :
    |U.trace| ≤ Fintype.card ι * T := by
  rw [Matrix.trace]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=univ) (fun i _ => hu i i)

lemma coeff_bound {M : ZMat ι} {S T : ℤ} {k : ℕ} (hs : 0 ≤ S)
    (hu : Bounded (recordOf M k).2 S) (hm : Bounded M T) :
    |(recordOf M (k+1)).1| ≤ Fintype.card ι * (Fintype.card ι * (S*T)) := by
  have hh := congrArg abs (trace_step M k)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (k:ℤ)+1)] at hh
  refine le_trans ?_ (hh.le.trans (trace_bound (mul_bound hs hu hm)))
  exact le_mul_of_one_le_right (abs_nonneg _) (by omega)

lemma next_bound {M : ZMat ι} {S T : ℤ} {k : ℕ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hu : Bounded (recordOf M k).2 S) (hm : Bounded M T) :
    let U := (Fintype.card ι + 1:ℤ)^2 * T
    |(recordOf M (k+1)).1| ≤ S*U ∧ Bounded (recordOf M (k+1)).2 (S*U) := by
  let d : ℤ := Fintype.card ι
  have hd : 0 ≤ d := by unfold d; positivity
  have hh : d*(d*(S*T)) + d*(S*T) ≤ S*((d+1)^2*T) := by
    have hu : 0 ≤ (d+1)*(S*T) := by positivity
    linarith
  have hc := coeff_bound hs hu hm
  refine ⟨hc.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ d*(S*T))).trans hh),?_⟩
  intro i j
  rw [adj_step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ((add_le_add ?_ (mul_bound hs hu hm i j)).trans hh)
  rw [Matrix.one_apply]
  split
  · simpa using hc
  · simp only [mul_zero,abs_zero]
    positivity

lemma record_bound {M : ZMat ι} {T : ℤ} (ht : 0 ≤ T) (hm : Bounded M T) (k : ℕ) :
    let S := ((Fintype.card ι + 1:ℤ)^2 * T)^k
    |(recordOf M k).1| ≤ S ∧ Bounded (recordOf M k).2 S := by
  induction k with
  | zero =>
    rw [record_start]
    constructor
    · simp
    · intro i j
      simp only [Matrix.one_apply,pow_zero]
      split <;> simp
  | succ k ih =>
    simp only [pow_succ]
    exact next_bound (by positivity) ht ih.2 hm

end
end BasisSampling.Program.Determinant

-- DetTable
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

abbrev Rows (d : ℕ) := Vector (Vector ℤ d) d

def save (M : ZMat (Fin d)) : Rows d :=
  Vector.ofFn fun i => Vector.ofFn (M i)

def read (r : Rows d) : ZMat (Fin d) :=
  Matrix.of fun i j => r[i.val][j.val]

@[simp] lemma read_save (M : ZMat (Fin d)) : read (save M) = M := by
  ext i j
  simp [read,save]

def stage (M : Rows d) (k : ℕ) (u : ℤ × Rows d) : ℤ × Rows d :=
  let B := save (read u.2 * read M)
  let c := (-(read B).trace) / ((k:ℤ)+1)
  (c,save (c • (1 : ZMat (Fin d)) + read B))

def store (x : ℤ × ZMat (Fin d)) := (x.1,save x.2)

lemma stage_ok (M : ZMat (Fin d)) (k : ℕ) (x : ℤ × ZMat (Fin d)) :
    stage (save M) k (store x) = store (tick M k x) := by
  simp only [stage,store,read_save,tick]

def iterate (M : Rows d) : ℕ → ℕ → ℤ × Rows d → ℤ × Rows d
  | 0, _, x => x
  | l+1, k, x => iterate M l (k+1) (stage M k x)

lemma iterate_ok (M : ZMat (Fin d)) (l k : ℕ) :
    iterate (save M) l k (store (compute M k)) = store (compute M (k+l)) := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [iterate,stage_ok,←compute,ih,show k+1+l = k+l.succ by omega]

def tableDet (M : ZMat (Fin d)) : ℤ :=
  (-1)^d * (iterate (save M) d 0 (1,save 1)).1

lemma tableDet_eq (M : ZMat (Fin d)) : tableDet M = M.det := by
  have hh := iterate_ok M d 0
  rw [zero_add] at hh
  rw [tableDet,show ((1:ℤ),save (1:ZMat (Fin d))) = store (compute M 0) from rfl,hh,
    ←value_eq,value,Fintype.card_fin]
  rfl

def enumerated (e : Fin d ≃ ι) (M : ZMat ι) := tableDet (M.submatrix e e)

theorem enumerated_eq (e : Fin d ≃ ι) (M : ZMat ι) : enumerated e M = M.det := by
  rw [enumerated,tableDet_eq,Matrix.det_submatrix_equiv_self]

end
end BasisSampling.Program.Determinant

-- DetBits
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma record_bits {M : ZMat ι} {N : ℕ} (hd : Fintype.card ι ≤ N)
    (hM : Bounded M (2^(2*N))) (k : ℕ) :
    |(compute M k).1| ≤ 2^(4*N*k) ∧ Bounded (compute M k).2 (2^(4*N*k)) := by
  have h : (Fintype.card ι:ℤ)+1 ≤ 2^N := by
    exact_mod_cast (show Fintype.card ι + 1 ≤ 2^N from
      (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self)
  have he : ((Fintype.card ι+1:ℤ)^2 * 2^(2*N))^k ≤ 2^(4*N*k) := by
    rw [pow_mul (2:ℤ) (4*N) k]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 4*N = N*2 + 2*N by omega,pow_add,pow_mul (2:ℤ) N 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
  have hu := record_bound (by positivity) hM k
  rw [compute_eq]
  exact ⟨hu.1.trans he,fun i j => (hu.2 i j).trans he⟩

end
end BasisSampling.Program.Determinant

-- IntegerFrame
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

abbrev ZMat (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Matrix (Axis I p r) (Axis I p r) ℤ

def detZ (Z : ZMat I p r) : ℤ :=
  Determinant.enumerated ((free I p r).orderIsoOfFin rfl).toEquiv Z

lemma detZ_eq (Z : ZMat I p r) : detZ Z = Z.det :=
  Determinant.enumerated_eq _ _

def factorAt (O : Subsets n → Bool) (c : Choice I p r) (j : Axis I p r) : ℤ :=
  slackZ O p (pre (c j).1.val (c j).2.val)

def factors (O : Subsets n → Bool) (c : Choice I p r) :=
  ∏ j, (factorAt O c j : ℝ)

def intFrame (τ : Admissible I p r) (c : Choice I p r) : ZMat I p r :=
  Matrix.of fun i j => (Program.denom p:ℤ) * intTransform τ (c j).1 i (c j).2

def bitAt (σ : Order n) (S : Subsets n) (k : ℕ) : ℤ :=
  if h : k < n then (if σ.symm ⟨k,h⟩ ∈ S then 1 else 0) else 0

def rayZ (τ : Admissible I p r) (S : Subsets n) (j : Axis I p r) :=
  bitAt τ.val S (j.val-1) - bitAt τ.val S j.val

lemma rayZ_eq (τ : Admissible I p r) (S : Subsets n) (j : Axis I p r) :
    (rayZ τ S j:ℝ) = ray τ S j := by
  simp [rayZ,bitAt,ray,gaps,diff,Polar.pos,Polar.mark,apply_dite Int.cast,apply_ite Int.cast]

lemma factor_pos (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (c : Choice I p r) (j : Axis I p r) :
    (0:ℝ) < factorAt O c j := by
  rw [factorAt,slackZ_eq hm ho]
  exact mul_pos (by exact_mod_cast denom_pos p) (slack_pos hm hp hr _ _)

lemma factors_pos (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (c : Choice I p r) : 0 < factors O c :=
  Finset.prod_pos fun i _ => factor_pos hm ho hp hr c i

lemma intFrame_eq (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    (intFrame τ c i j:ℝ) = frame τ c i j * (factorAt O c j:ℝ) := by
  have he : (intTransform τ (c j).1 i (c j).2:ℝ) = transform τ (c j).1 i (c j).2 := by
    rw [←int_map]; rfl
  change (((Program.denom p:ℤ) * intTransform τ (c j).1 i (c j).2:ℤ):ℝ) =
    cellMap (c j).1 τ i (c j).2 * _
  rw [Int.cast_mul,Int.cast_natCast,he,cellMap,Matrix.mul_diagonal,length,
    factorAt,slackZ_eq hm ho]
  have h := (slack_pos hm hp hr (c j).1 (c j).2).ne'
  field_simp

lemma det_scaled (O : Subsets n → Bool) (c : Choice I p r) (V : Square I p r)
    (Z : ZMat I p r) (h : ∀ i j, (Z i j:ℝ) = V i j * (factorAt O c j:ℝ)) :
    (Z.det:ℝ) = V.det * factors O c := by
  have he : (Int.castRingHom ℝ).mapMatrix Z =
      V * Matrix.diagonal (fun j => (factorAt O c j:ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact h i j
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det,he,Matrix.det_mul,Matrix.det_diagonal]
  rfl

end
end BasisSampling.Program.Minimize

-- IntegerTest
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def replaced (O : Subsets n → Bool) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (S : Subsets n) : ZMat I p r :=
  (intFrame τ c).updateCol j (fun i => rayZ τ S i * factorAt O c j)

def testZ (O : Subsets n → Bool) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (s : ℤ) (S : Subsets n) : ℤ :=
  2 * |detZ (intFrame τ c)| * slackZ O p S -
    s * (Program.denom p:ℤ) * detZ (replaced O τ c j S)

lemma intFrame_det (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r) :
    ((intFrame τ c).det:ℝ) = (frame τ c).det * factors O c :=
  det_scaled _ _ _ _ (intFrame_eq hm ho hp hr τ c)

lemma replaced_det (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (S : Subsets n) :
    ((replaced O τ c j S).det:ℝ) = cofactor (frame τ c) j (ray τ S) * factors O c := by
  rw [cofactor_value]
  apply det_scaled
  intro i k
  rw [replaced,Matrix.updateCol_apply,Matrix.updateCol_apply]
  by_cases h : k = j
  · subst k
    simp only [if_true,Int.cast_mul,rayZ_eq]
  · rw [if_neg h,if_neg h]
    exact intFrame_eq hm ho hp hr _ _ _ _

lemma testZ_eq (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (s : ℤ) (S : Subsets n) :
    (testZ O τ c j s S:ℝ) =
      ((Program.denom p:ℝ) * factors O c) * testValue τ (frame τ c) j (s:ℝ) S := by
  rw [testZ,detZ_eq,detZ_eq,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_abs,intFrame_det hm ho hp hr,
    abs_mul,abs_of_pos (factors_pos hm ho hp hr c),slackZ_eq hm ho,Int.cast_mul,
    replaced_det hm ho hp hr,Int.cast_mul,Int.cast_natCast,testValue]
  push_cast
  ring

end
end BasisSampling.Program.Minimize

-- IntegerDet
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

lemma slackZ_budget (hm : matroid I) (ho : Agrees O I) (hp : Promised I p) (S : Subsets n) :
    |(slackZ O p S:ℝ)| ≤ 2 ^ (2*N p) := by
  rw [slackZ_eq hm ho,abs_mul,abs_of_nonneg (slack_nonneg hm hp _),
    abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ)),two_mul,pow_add]
  refine mul_le_mul (denom_budget p) ((slack_le hp _).trans ?_)
    (slack_nonneg hm hp _) (by positivity)
  linarith [dim_budget p]

lemma int_entry (hm : matroid I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    |(intFrame τ c i j:ℝ)| ≤ 2 ^ (2*N p) := by
  have he : (intTransform τ (c j).1 i (c j).2:ℝ) = transform τ (c j).1 i (c j).2 := by
    rw [←int_map]; rfl
  change |(((Program.denom p:ℤ)*intTransform τ (c j).1 i (c j).2:ℤ):ℝ)| ≤ _
  rw [Int.cast_mul,Int.cast_natCast,he,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ))]
  refine (mul_le_of_le_one_right (by positivity) (transform_bound hm hp _ _ _ _)).trans
    ((denom_budget p).trans ?_)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma ray_budget (τ : Admissible I p r) (S : Subsets n) (i : Axis I p r) :
    |(rayZ τ S i:ℝ)| ≤ 1 := by
  have hh (k : ℕ) : bitAt τ.val S k = 0 ∨ bitAt τ.val S k = 1 := by
    unfold bitAt
    split_ifs <;> simp
  unfold rayZ
  rcases hh (i.val-1) with h|h <;> rcases hh i.val with u|u <;> rw [h,u] <;> norm_num

lemma replaced_entry (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (j : Axis I p r) (S : Subsets n)
    (i k : Axis I p r) :
    |(replaced O τ c j S i k:ℝ)| ≤ 2 ^ (2*N p) := by
  rw [replaced,Matrix.updateCol_apply]
  split
  · rw [Int.cast_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ray_budget _ _ _)).trans
      (slackZ_budget hm ho hp _)
  · exact int_entry hm hp _ _ _ _

lemma det_budget (Z : ZMat I p r)
    (hZ : ∀ i j, |(Z i j:ℝ)| ≤ 2 ^ (2*N p)) :
    |(Z.det:ℝ)| ≤ 2 ^ (3*N p ^ 2) := by
  let d := Fintype.card (Axis I p r)
  have hd : d ≤ N p := axis_size _ _ _
  have hb : (d:ℝ) ≤ 2 ^ N p := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self (n:=N p)).le
  have hf : (Nat.factorial d:ℝ) ≤ 2 ^ (N p ^ 2) := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hb d).trans (pow_bound hd))
    exact_mod_cast Nat.factorial_le_pow d
  have h := Matrix.det_le (A:=(Int.castRingHom ℝ).mapMatrix Z)
    (abv:=AbsoluteValue.abs) (x:=(2:ℝ) ^ (2*N p)) hZ
  rw [nsmul_eq_mul,← RingHom.map_det] at h
  refine h.trans ?_
  rw [show 3*N p ^ 2 = N p^2 + (N p^2 + N p^2) by ring,pow_add,pow_add,
    two_mul,pow_add,mul_pow]
  exact mul_le_mul hf (mul_self_le_mul_self (by positivity) (pow_bound hd))
    (by positivity) (by positivity)

end
end BasisSampling.Program.Minimize

-- FrameMinimum
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def budget (p : Fin n → ℚ) := 3 * N p ^ 2 + 2*N p + 2

lemma test_size (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (j : Axis I p r) {s : ℤ} (hs : |s| = 1) :
    Size (testZ O τ c j s) (budget p) := by
  intro S
  let M := (2:ℝ)^(3*N p^2)
  let D := (2:ℝ)^(2*N p)
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have h1 := det_budget _ (int_entry hm hp τ c)
  have h2 := det_budget _ (replaced_entry hm ho hp τ c j S)
  have h3 : (Program.denom p:ℝ) ≤ D := (denom_budget p).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs' : |(s:ℝ)| = 1 := by exact_mod_cast hs
  rw [testZ,detZ_eq,detZ_eq,Int.cast_sub]
  simp only [Int.cast_mul,Int.cast_abs,Int.cast_natCast,Int.cast_ofNat]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_mul ((s:ℝ) * _),abs_mul (s:ℝ),hs',one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ))]
  have hh : 2 * |((intFrame τ c).det:ℝ)| ≤ 2*M :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  refine (add_le_add (mul_le_mul hh (slackZ_budget hm ho hp S)
    (abs_nonneg _) (by positivity)) (mul_le_mul h3 h2 (abs_nonneg _) hD)).trans ?_
  rw [budget,pow_add,pow_add]
  change 2*M*D + D*M ≤ M*D*2^2
  nlinarith [mul_nonneg hM hD]

def witness (O : Subsets n → Bool) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (s : ℤ) := minimize (testZ O τ c j s) (budget p)

theorem witness_le (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) (τ : Admissible I p r)
    (c : Choice I p r) (j : Axis I p r) {s : ℤ} (hs : |s| = 1) (S : Subsets n) :
    testValue τ (frame τ c) j (s:ℝ) (witness O τ c j s) ≤ testValue τ (frame τ c) j (s:ℝ) S :=
  scaled_min (mul_pos (by exact_mod_cast denom_pos p : (0:ℝ) < Program.denom p)
    (factors_pos hm ho hp hr c)) (submodular_test hm _ _ _ _)
    (testZ_eq hm ho hp hr τ c j s) hn (test_size hm ho hp τ c j hs) S

end
end BasisSampling.Program.Minimize

-- BlockSorting
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def cutsZ (O : Subsets n → Bool) (p : Fin n → ℚ) (r : Order n) :=
  (range (n+1)).filter (fun k => slackZ O p (pre r k) = 0)

lemma cuts_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n) :
    cutsZ O p r = tight I p r := by
  ext k
  have hd : (0:ℝ) < Program.denom p := by exact_mod_cast denom_pos p
  simp only [cutsZ,tight,mem_filter]
  rw [← Int.cast_eq_zero (α:=ℝ),slackZ_eq hm ho,mul_eq_zero,or_iff_right hd.ne']

def sectionOf (t : Finset ℕ) (k : ℕ) := (t.filter (· ≤ k)).card

lemma section_lt {t : Finset ℕ} {a b k : ℕ} (ht : k ∈ t) (ha : a < k) (hb : k ≤ b) :
    sectionOf t a < sectionOf t b := by
  have h : t.filter (· ≤ a) ⊆ t.filter (· ≤ b) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans (ha.le.trans hb)⟩
  exact Finset.card_lt_card ((ssubset_iff_of_subset h).mpr
    ⟨k,mem_filter.mpr ⟨ht,hb⟩,fun e => ha.not_ge (mem_filter.mp e).2⟩)

lemma adjacent_eq {t : Finset ℕ} {k : ℕ} (hk : k ∉ t) :
    sectionOf t (k-1) = sectionOf t k := by
  unfold sectionOf
  congr 1
  ext j
  simp only [mem_filter]
  have h : j ∈ t → j ≠ k := fun hj e => hk (e ▸ hj)
  grind

variable {α : Type} [LinearOrder α]

def byBlock (t : Finset ℕ) (r : Order n) (x : Fin n → α) : Order n :=
  (Tuple.sort (fun i => toLex (sectionOf t (r i).val,x i))).symm

lemma ordered {t : Finset ℕ} {x : Fin n → α} {i j : Fin n}
    (h : byBlock t r x i ≤ byBlock t r x j) :
    sectionOf t (r i).val < sectionOf t (r j).val ∨
    sectionOf t (r i).val = sectionOf t (r j).val ∧ x i ≤ x j := by
  have hh := Tuple.monotone_sort (fun k => toLex (sectionOf t (r k).val,x k)) h
  simpa only [byBlock,Function.comp_apply,Equiv.apply_symm_apply,Prod.Lex.toLex_le_toLex] using hh

lemma sorted_compatible (t : Finset ℕ) (ht : t = tight I p r) (x : Fin n → α) :
    compatible I p r (byBlock t r x) := by
  intro k hk
  by_contra he
  obtain ⟨i,j,hi,hj,hi',hj'⟩ := reversed he
  have hleft := (mem_pre.mp hi).trans_le (le_of_not_gt (mt mem_pre.mpr hj))
  have hright := section_lt (ht.symm ▸ hk : k ∈ t) (mem_pre.mp hj')
    (le_of_not_gt (mt mem_pre.mpr hi'))
  rcases ordered (Fin.le_def.mpr hleft.le) with h|h
  · exact hright.not_ge h.le
  · exact hright.not_ge h.1.le

lemma section_preserved (σ : Admissible I p r) (i : Fin n) :
    sectionOf (tight I p r) (r i).val = sectionOf (tight I p r) (σ.val i).val := by
  unfold sectionOf
  congr 1
  ext k
  simp only [mem_filter]
  by_cases hk : k ∈ tight I p r
  · have hh : (σ.val i).val < k ↔ (r i).val < k := by
      rw [←mem_pre,←mem_pre,σ.property k hk]
    exact and_congr_right fun _ => by rw [←not_lt,←not_lt,hh]
  · simp [hk]

end
end BasisSampling.Program.Minimize

-- SortScores
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

variable {α : Type} [LinearOrder α]

def sortKey (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n)
    (x : Fin n → α) : Admissible I p r :=
  ⟨byBlock (cutsZ O p r) r x,sorted_compatible _ (cuts_eq hm ho p r) _⟩

lemma sorted_gaps (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (r : Order n) (x : Fin n → α) (y : Score n) (hx : ∀ i j, x i ≤ x j → y j ≤ y i)
    (k : Axis I p r) : 0 ≤ gaps (sortKey hm ho p r x) y k := by
  let σ := sortKey hm ho p r x
  obtain ⟨hl,hu⟩ := bounds hm hp k
  let a : Fin n := ⟨k.val-1,by omega⟩
  let b : Fin n := ⟨k.val,hu⟩
  let i := σ.val.symm a
  let j := σ.val.symm b
  have hi : σ.val i = a := σ.val.apply_symm_apply a
  have hj : σ.val j = b := σ.val.apply_symm_apply b
  have hb : byBlock (cutsZ O p r) r x i ≤ byBlock (cutsZ O p r) r x j := by
    change σ.val i ≤ σ.val j
    rw [hi,hj]
    exact Fin.le_def.mpr (Nat.sub_le _ _)
  have he : sectionOf (cutsZ O p r) (r i).val = sectionOf (cutsZ O p r) (r j).val := by
    rw [cuts_eq hm ho,section_preserved σ,section_preserved σ,hi,hj]
    exact adjacent_eq (mem_sdiff.mp k.property).2
  have hxy := hx i j ((ordered hb).resolve_left (not_lt.mpr he.ge)).2
  rw [gaps,diff,sub_nonneg,Polar.pos,dif_pos hu,Polar.pos,dif_pos (show k.val-1<n by omega)]
  exact hxy

def markOrder (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n)
    (S : Subsets n) : Admissible I p r :=
  sortKey hm ho p r (fun i => if i ∈ S then (0:ℕ) else 1)

lemma markOrder_nonneg (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (r : Order n) (S : Subsets n) (j : Axis I p r) :
    0 ≤ ray (markOrder hm ho p r S) S j := by
  unfold ray markOrder
  apply sorted_gaps hm ho hp
  intro i k
  unfold Polar.mark
  split_ifs <;> norm_num

end
end BasisSampling.Program.Minimize

-- FrameTrials
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def productZ (O : Subsets n → Bool) (c : Choice I p r) :=
  ∏ j, factorAt O c j

def wins (O : Subsets n → Bool) (τ : Admissible I p r) (c d : Choice I p r) : Bool :=
  decide (2 * |detZ (intFrame τ c)| * productZ O d <
    |detZ (intFrame τ d)| * productZ O c)

lemma productZ_eq (O : Subsets n → Bool) (c : Choice I p r) :
    (productZ O c:ℝ) = factors O c := by simp [productZ,factors]

lemma wins_iff (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c d : Choice I p r) :
    wins O τ c d = true ↔ 2 * |(frame τ c).det| < |(frame τ d).det| := by
  have hc := factors_pos hm ho hp hr c
  have hd := factors_pos hm ho hp hr d
  rw [wins,detZ_eq,detZ_eq,decide_eq_true_eq,←Int.cast_lt (R:=ℝ)]
  simp only [Int.cast_mul,Int.cast_abs,Int.cast_ofNat,productZ_eq,
    intFrame_det hm ho hp hr,abs_mul,abs_of_pos hc,abs_of_pos hd]
  rw [←mul_assoc, mul_assoc (2 * |(frame τ c).det|),mul_assoc |(frame τ d).det|,
    mul_comm (factors O d),mul_lt_mul_iff_left₀ (mul_pos hc hd)]

abbrev Trial (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Axis I p r × Bool × Axis I p r

def signOf (b : Bool) : ℤ := if b then 1 else -1

def candidate (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (u : Trial I p r) : Choice I p r :=
  let S := witness O τ c u.1 (signOf u.2.1)
  Function.update c u.1 (markOrder hm ho p r S,u.2.2)

lemma candidate_iff (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r) (u : Trial I p r) :
    wins O τ c (candidate hm ho τ c u) = true ↔ Improves τ c (candidate hm ho τ c u) := by
  rw [wins_iff hm ho hp hr,Improves]
  exact ⟨fun h => ⟨⟨u.1,_,rfl⟩,h⟩,And.right⟩

lemma locate_signed (hn : 0 < n) (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (b : Bool) (S : Subsets n)
    (h : testValue τ (frame τ c) j (signOf b:ℝ) S < 0) :
    ∃ u, wins O τ c (candidate hm ho τ c u) = true := by
  have hs : |signOf b| = 1 := by cases b <;> norm_num [signOf]
  let T := witness O τ c j (signOf b)
  have he : testValue τ (frame τ c) j (signOf b:ℝ) T < 0 :=
    (witness_le hn hm ho hp hr τ c j hs S).trans_lt h
  have hu : testValue τ (frame τ c) j 1 T < 0 ∨ testValue τ (frame τ c) j (-1) T < 0 := by
    rcases b with _|_
    · exact Or.inr (by simpa [signOf] using he)
    · exact Or.inl (by simpa [signOf] using he)
  obtain ⟨i,hi⟩ := locate_column hm hp hr (markOrder hm ho p r T) τ c j T
    (markOrder_nonneg hm ho hp r T) hu
  exact ⟨(j,b,i),(candidate_iff hm ho hp hr τ c _).mpr hi⟩

lemma candidate_exists (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) (τ : Admissible I p r)
    (c : Choice I p r) (h : ¬Stable τ (frame τ c)) :
    ∃ u, wins O τ c (candidate hm ho τ c u) = true := by
  rw [stable_iff hm hp hr] at h
  push Not at h
  obtain ⟨j,S,h⟩ := h
  rcases lt_or_ge (testValue τ (frame τ c) j 1 S) 0 with h'|h'
  · exact locate_signed hn hm ho hp hr τ c j true S (by simpa [signOf] using h')
  · exact locate_signed hn hm ho hp hr τ c j false S (by simpa [signOf] using h h')

end
end BasisSampling.Program.Minimize

-- SelectPivot
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def axes (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : List (Axis I p r) :=
  Finset.univ.sort (· ≤ ·)

def trials (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : List (Trial I p r) :=
  (axes I p r).flatMap fun i =>
    [true,false].flatMap fun b => (axes I p r).map fun j => (i,b,j)

lemma mem_axes (i : Axis I p r) : i ∈ axes I p r := by
  simp [axes]

lemma mem_trials (u : Trial I p r) : u ∈ trials I p r := by
  obtain ⟨i,b,j⟩ := u
  refine List.mem_flatMap.mpr ⟨i,mem_axes _,List.mem_flatMap.mpr ⟨b,?_,
    List.mem_map.mpr ⟨j,mem_axes _,rfl⟩⟩⟩
  cases b <;> simp

lemma trials_length (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    (trials I p r).length = 2 * Fintype.card (Axis I p r)^2 := by
  simp [trials,List.length_flatMap,axes]
  ring

def pivot (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) : Option (Choice I p r) :=
  ((trials I p r).find? fun u => wins O τ c (candidate hm ho τ c u)).map
    (candidate hm ho τ c)

lemma pivot_good (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) {τ : Admissible I p r} {c d : Choice I p r}
    (h : pivot hm ho τ c = some d) : Improves τ c d := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  have hw := List.find?_some hu
  exact (candidate_iff hm ho hp hr τ c u).mp hw

lemma pivot_done (hn : 0 < n) (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) {τ : Admissible I p r} {c : Choice I p r}
    (h : pivot hm ho τ c = none) : Stable τ (frame τ c) := by
  by_contra he
  obtain ⟨u,hu⟩ := candidate_exists hn hm ho hp hr τ c he
  simp only [pivot,Option.map_eq_none_iff,List.find?_eq_none] at h
  exact h u (mem_trials u) hu

end
end BasisSampling.Program.Minimize

-- ComputeFrame
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def search (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r) :
    ℕ → Choice I p r → Choice I p r
  | 0, c => c
  | k+1, c =>
    match pivot hm ho τ c with
    | none => c
    | some d => search hm ho τ k d

lemma search_correct (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) {τ : Admissible I p r}
    {k l : ℕ} {c : Choice I p r} (hc : Updates τ l c) (hk : 3*N p^2 < l+k) :
    ∃ j, Updates τ j (search hm ho τ k c) ∧ Stable τ (frame τ (search hm ho τ k c)) := by
  induction k generalizing l c with
  | zero =>
    have := (pivot_count hm hp hr hc).1
    omega
  | succ k ih =>
    rw [search]
    cases he : pivot hm ho τ c with
    | none => exact ⟨l,hc,pivot_done hn hm ho hp hr he⟩
    | some d => exact ih (.next hc (pivot_good hm ho hp hr he)) (by omega)

def condition (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r) :=
  search hm ho τ (3*N p^2+1) (Polar.initial τ)

theorem conditioned (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) (τ : Admissible I p r) :
    let c := condition hm ho τ
    (frame τ c).det ≠ 0 ∧ Stable τ (frame τ c) ∧
      simplex I p r ⊆ rounded τ (frame τ c) ∧
      ∀ x ∈ rounded τ (frame τ c), ∀ i, |x i| ≤ 2 := by
  obtain ⟨k,hk,h⟩ := search_correct hn hm ho hp hr (τ:=τ) (k:=3*N p^2+1)
    Updates.start (by omega)
  have he := (pivot_count hm hp hr hk).2
  exact ⟨he,h,Polar.inner hm hp hr τ _,fun _ hx => Polar.outer hm hp hr τ he h hx⟩

end
end BasisSampling.Program.Minimize

-- ChosenFrame
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def independence (I : Subsets n → Prop) (S : Subsets n) : Bool := ask I (setBits S)

lemma independence_ok (I : Subsets n → Prop) : Agrees (independence I) I := by
  intro S
  rw [independence,Pass.ask_set,decide_eq_true_eq]

lemma frame_arithmetic {Z : ZMat I p r}
    (h : ∀ i j, |(Z i j : ℝ)| ≤ 2^(2*N p)) (k : ℕ) :
    |(Determinant.compute Z k).1| ≤ 2^(4*N p*k) ∧
      Determinant.Bounded (Determinant.compute Z k).2 (2^(4*N p*k)) := by
  apply Determinant.record_bits (axis_size I p r)
  intro i j
  exact_mod_cast h i j

theorem computed_flow (hn : 0 < n) (hm : matroid I) (hp : Promised I p) :
    let r := orderOf (independence I) p
    let τ := BitsDraw.ref I p r
    let c := condition hm (independence_ok I) τ
    MaxChain I p r ∧ Walk.Flow (stationary I p r) (kernel τ c) (inverseGap p : ℝ)⁻¹ := by
  intro r τ c
  have hr : MaxChain I p r := order_maximal hn hm (independence_ok I) hp
  have hc := conditioned hn hm (independence_ok I) hp hr τ
  exact ⟨hr,flow hm hp hr τ c hc.1 hc.2.1⟩

theorem computed_accuracy (hn : 0 < n) (hm : matroid I) (hp : Promised I p) :
    let r := orderOf (independence I) p
    let τ := BitsDraw.ref I p r
    let c := condition hm (independence_ok I) τ
    let μ := stationary I p r
    ∀ (v : Admissible I p r → ℝ), law v → ∀ q : ℕ,
      let ν := Walk.iterate μ (kernel τ c) v (stepsNeeded p q)
      let d := Walk.dyad q
      (∀ σ, |ν σ - μ σ| ≤ d * μ σ) ∧ law (residual μ ν d) ∧
        ∀ σ, (1-d)*ν σ + d * residual μ ν d σ = μ σ := by
  obtain ⟨hr,h⟩ := computed_flow hn hm hp
  exact fun _ hv q => order_correction hm hp hr h le_rfl hv q

end
end BasisSampling.Program.Minimize

-- Survey
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {n b : ℕ} {ι α : Type} [DecidableEq ι]

def survey (v : ι → Row n) (F : (ι → Bool) → Plan n α) :
    List ι → (ι → Bool) → Plan n α
  | [], s => F s
  | j::l, s => .ask (v j) (survey v F l (Function.update s j true))
      (survey v F l (Function.update s j false))

def readTests (v : ι → Row n) (i : Grid n b) :
    List ι → (ι → Bool) → Option (ι → Bool)
  | [], s => some s
  | j::l, s => (test (v j) i).bind fun a => readTests v i l (Function.update s j a)

lemma survey_probe (v : ι → Row n) (F : (ι → Bool) → Plan n α)
    (l : List ι) (s : ι → Bool) (i : Grid n b) :
    (survey v F l s).probe i = (readTests v i l s).bind fun a => (F a).probe i := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [survey,probe,readTests]
    cases test (v j) i with
    | none => rfl
    | some a => cases a <;> exact ih _

lemma survey_depth (v : ι → Row n) (F : (ι → Bool) → Plan n α)
    {k : ℕ} (h : ∀ a, (F a).depth ≤ k) (l : List ι) (s : ι → Bool) :
    (survey v F l s).depth ≤ k+l.length := by
  induction l generalizing s with
  | nil => exact h s
  | cons j l ih =>
    rw [survey,depth,List.length_cons,←add_assoc]
    exact Nat.add_le_add_right (max_le (ih _) (ih _)) _

noncomputable def signs (v : ι → Row n) (x : Vec n) (j : ι) : Bool :=
  decide (0 ≤ (v j).val x)

lemma survey_answer (v : ι → Row n) (F : (ι → Bool) → Plan n α)
    (l : List ι) (s : ι → Bool) (x : Vec n) (hs : ∀ j, j ∉ l → s j = signs v x j) :
    (survey v F l s).answer x = (F (signs v x)).answer x := by
  induction l generalizing s with
  | nil =>
    have he : s = signs v x := funext (fun j => hs j (by simp))
    rw [survey,he]
  | cons j l ih =>
    have hh : ∀ k, k ∉ l → Function.update s j (signs v x j) k = signs v x k := by
      intro k hk
      by_cases he : k = j
      · simp [he]
      · simp [he,hs k (by simp [he,hk])]
    have hu := ih _ hh
    rw [survey,answer]
    split
    · rename_i ha
      simpa only [signs,decide_eq_true ha] using hu
    · rename_i ha
      simpa only [signs,decide_eq_false ha] using hu

end BasisSampling.Geometry.Exact.Binary.Plan

-- CompareRows
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {n b : ℕ} {ι α : Type} [Fintype ι] [LinearOrder ι]

def pairs (ι : Type) [Fintype ι] [LinearOrder ι] : List (ι × ι) :=
  let l := (univ : Finset ι).sort (· ≤ ·)
  l.flatMap fun i => l.map fun j => (i,j)

lemma mem_pairs (a : ι × ι) : a ∈ pairs ι := by
  obtain ⟨i,j⟩ := a
  exact List.mem_flatMap.mpr ⟨i,(mem_sort _).mpr (mem_univ i),
    List.mem_map.mpr ⟨j,(mem_sort _).mpr (mem_univ j),rfl⟩⟩

lemma pairs_length (ι : Type) [Fintype ι] [LinearOrder ι] :
    (pairs ι).length = Fintype.card ι * Fintype.card ι := by
  simp [pairs,List.length_flatMap]

def difference (v : ι → Row n) (p : ι × ι) := (v p.2).minus (v p.1)

def ranks (a : ι × ι → Bool) (i : ι) := (univ.filter fun j => a (i,j) = false).card

noncomputable def orderedAt (v : ι → Row n) (x : Vec n) :=
  ranks (signs (difference v) x)

omit [LinearOrder ι] in
lemma strict_set (v : ι → Row n) (x : Vec n) (i : ι) :
    orderedAt v x i = (univ.filter fun j => (v j).val x < (v i).val x).card := by
  simp [orderedAt,ranks,signs,difference,sub_nonneg]

omit [LinearOrder ι] in
lemma ranks_le (v : ι → Row n) (x : Vec n) (i j : ι) :
    orderedAt v x i ≤ orderedAt v x j ↔ (v i).val x ≤ (v j).val x := by
  rw [strict_set,strict_set]
  constructor
  · intro h
    by_contra! hji
    have hh : (univ.filter fun a => (v a).val x < (v j).val x) ⊂
        (univ.filter fun a => (v a).val x < (v i).val x) := by
      constructor
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hji⟩
      · intro hs
        exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ j,hji⟩))).2
    exact h.not_gt (card_lt_card hh)
  · intro h
    exact card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans_le h⟩

def compareRows (v : ι → Row n) (F : (ι → ℕ) → Plan n α) :=
  survey (difference v) (fun u => F (ranks u)) (pairs ι) (fun _ => false)

lemma compare_depth (v : ι → Row n) (F : (ι → ℕ) → Plan n α) {k : ℕ}
    (h : ∀ a, (F a).depth ≤ k) :
    (compareRows v F).depth ≤ k + Fintype.card ι * Fintype.card ι := by
  rw [←pairs_length]
  exact survey_depth _ _ (fun _ => h _) _ _

lemma compare_answer (v : ι → Row n) (F : (ι → ℕ) → Plan n α) (x : Vec n) :
    (compareRows v F).answer x = (F (orderedAt v x)).answer x :=
  survey_answer _ _ _ _ _ (fun _ hj => False.elim (hj (mem_pairs _)))

lemma compare_probe (v : ι → Row n) (F : (ι → ℕ) → Plan n α) (i : Grid n b) :
    (compareRows v F).probe i =
      (readTests (difference v) i (pairs ι) (fun _ => false)).bind
        fun u => (F (ranks u)).probe i := survey_probe _ _ _ _ _

end BasisSampling.Geometry.Exact.Binary.Plan

-- SpacingRows
namespace BasisSampling.Geometry.Exact.Spacings
open Compute Finset Binary.Plan
variable {d m : ℕ}

def projection (a : Fin d → Fin m) (i : Fin d) : Row m := Row.project (a i)

def interval (a : Fin d → Fin m) (t : Fin d → ℕ) (i : Fin d) :=
  let v := fun j => projection a (Tuple.sort t j)
  (v i).minus (if h : (Iio i).Nonempty then v ((Iio i).max' h) else Row.scalar 0)

lemma previous (y : Vec d) (i : Fin d) :
    (∑ j ∈ Iio i, gaps y j) =
      if h : (Iio i).Nonempty then y ((Iio i).max' h) else 0 := by
  split
  · rename_i h
    let j := (Iio i).max' h
    have hj : j < i := mem_Iio.mp (max'_mem _ _)
    have he : Iio i = Iic j := by
      ext k
      exact ⟨fun hk => mem_Iic.mpr (le_max' _ _ hk),
        fun hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hj)⟩
    change (∑ k ∈ Iio i, gaps y k) = y j
    rw [he,←initialSums_sum,recover]
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]

lemma interval_eq (a : Fin d → Fin m) (t : Fin d → ℕ) (x : Vec m) (i : Fin d) :
    (interval a t i).val x = gaps ((x ∘ a) ∘ Tuple.sort t) i := by
  let y := (x ∘ a) ∘ Tuple.sort t
  have hh : ∑ j ∈ Iic i, gaps y j = y i := by rw [←initialSums_sum,recover]
  rw [←sum_Iio_add_eq_sum_Iic,previous] at hh
  change _ = gaps y i
  rw [←sub_eq_iff_eq_add'.mpr hh.symm]
  unfold interval
  simp only [Row.val_minus]
  split <;> simp [y,projection]

lemma arranged (a : Fin d → Fin m) (x : Vec m) :
    arrange (x ∘ a) = (x ∘ a) ∘ Tuple.sort (orderedAt (projection a) x) := by
  apply (Tuple.comp_sort_eq_comp_iff_monotone.mpr _).symm
  intro i j hij
  have h := Tuple.monotone_sort (orderedAt (projection a) x) hij
  have hh := (ranks_le (projection a) x _ _).mp h
  simpa [projection] using hh

lemma spacing_row (a : Fin d → Fin m) (x : Vec m) (i : Fin d) :
    (interval a (orderedAt (projection a) x) i).val x = sample (x ∘ a) i := by
  rw [interval_eq,sample,arranged]

end BasisSampling.Geometry.Exact.Spacings

-- ProposalRows
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def querySlack (O : Subsets n → Bool) (p : Fin n → ℚ) (S : Subsets n) : ℚ :=
  (rankQuery O S:ℚ) - ∑ i ∈ S, p i

def queryCell (O : Subsets n → Bool) (τ σ : Admissible I p r) (i j : Axis I p r) :=
  changeQ τ σ i j * (querySlack O p (pre σ.val j.val))⁻¹

def queryFrame (O : Subsets n → Bool) (τ : Admissible I p r)
    (c : Choice I p r) (i j : Axis I p r) :=
  queryCell O τ (c j).1 i (c j).2

lemma querySlack_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (S : Subsets n) :
    (querySlack O p S:ℝ) = slack I p S := by
  simp [querySlack,rank_eq hm ho,slack]

lemma queryCell_eq (hm : matroid I) (ho : Agrees O I) (τ σ : Admissible I p r)
    (i j : Axis I p r) : (queryCell O τ σ i j:ℝ) = cellMap σ τ i j := by
  rw [queryCell,Rat.cast_mul,Rat.cast_inv,changeQ_eq,querySlack_eq hm ho,
    cellMap,Matrix.mul_diagonal,length]

lemma queryFrame_eq (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (i j : Axis I p r) : (queryFrame O τ c i j:ℝ) = frame τ c i j :=
  queryCell_eq hm ho _ _ _ _

def offset (N : ℕ) (s : Bool) (k : Fin m) :=
  ((Row.project k).times (2*width N)).plus
    (Row.scalar ((if s then 2 else -2) * width N - width N))

def propose (O : Subsets n → Bool) (τ σ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (t : Fin d → ℕ) (i : Axis I p r) :=
  (Row.linear univ (queryCell O τ σ i)
    (fun j => Spacings.interval (fun k => a (.inl k)) t (e j))).plus
    (Row.linear univ (queryFrame O τ c i)
      (fun j => offset (N p) s (a (.inr (e j)))))

lemma offset_eq (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (x : Vec m) (i : Axis I p r) :
    (offset (N p) s (a (.inr (e i)))).val x =
      Spacings.move e (side I p r s) (radius (N p)) (Spacings.split a x).2 i := by
  cases s <;> simp [offset,Spacings.move,Spacings.shift,Spacings.split,
    side,center,width_eq]

def firstBatch (a : Fin d ⊕ Fin d ≃ Fin m) :=
  Spacings.projection (fun k => a (.inl k))

lemma propose_eq (hm : matroid I) (ho : Agrees O I) (τ σ : Admissible I p r)
    (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (x : Vec m) (i : Axis I p r) :
    (propose O τ σ c e a s (orderedAt (firstBatch a) x) i).val x =
    (frame τ c).mulVec (proposal τ σ c e a (side I p r s) (radius (N p)) x) i := by
  rw [proposal,Function.comp_apply,Spacings.destination,place,Matrix.mulVec_add,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  simp only [propose,Row.val_plus,Row.val_linear,queryCell_eq hm ho,queryFrame_eq hm ho,
    offset_eq e a s x,firstBatch,Spacings.spacing_row,Pi.add_apply,Matrix.mulVec,dotProduct]
  rfl

end
end BasisSampling.Program.Minimize

-- ScoreRows
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def scoreRow (τ : Admissible I p r) (v : Axis I p r → Row m) (i : Fin n) : Row m :=
  Row.linear univ (fun j => if i ∈ pre τ.val j.val then 1 else 0) v

def valueOf (v : Axis I p r → Row m) (x : Vec m) : Polar.Vector I p r :=
  fun i => (v i).val x

lemma scoreRow_eq (τ : Admissible I p r) (v : Axis I p r → Row m)
    (x : Vec m) (i : Fin n) :
    (scoreRow τ v i).val x = Polar.score τ (valueOf v x) i := by
  simp [scoreRow,Row.val_linear,Polar.score,valueOf,apply_ite Rat.cast,ite_mul]

def orderedTile (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n)
    (t : Fin n → ℕ) :=
  sortKey hm ho p r (fun i => OrderDual.toDual (t i))

lemma tile_order (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (v : Axis I p r → Row m) (x : Vec m) :
    let σ := orderedTile hm ho p r (orderedAt (scoreRow τ v) x)
    ∀ j, 0 ≤ (transform σ τ).mulVec (valueOf v x) j := by
  intro σ
  rw [coordinates hm hp]
  apply sorted_gaps hm ho hp
  intro i j h
  rw [←scoreRow_eq,←scoreRow_eq]
  exact (ranks_le _ _ _ _).mp h

def cap (O : Subsets n → Bool) (τ σ : Admissible I p r) (v : Axis I p r → Row m) :=
  (Row.scalar 1).minus (Row.linear univ (fun j => querySlack O p (pre σ.val j.val))
    (fun j => Row.linear univ (changeQ σ τ j) v))

lemma cap_eq (hm : matroid I) (ho : Agrees O I) (τ σ : Admissible I p r)
    (v : Axis I p r → Row m) (x : Vec m) :
    (cap O τ σ v).val x = 1 - Polar.cost σ ((transform σ τ).mulVec (valueOf v x)) := by
  simp [cap,Row.val_linear,querySlack_eq hm ho,Polar.cost,Matrix.mulVec,dotProduct,valueOf]

def selectTree (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) :=
  compareRows (scoreRow τ v) fun t =>
    let σ := orderedTile hm ho p r t
    Plan.ask (cap O τ σ v) (.leaf σ) (.leaf i)

lemma select_depth (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) :
    (selectTree hm ho τ i v).depth ≤ 1 + n*n := by
  conv_rhs => rw [←Fintype.card_fin n]
  unfold selectTree
  apply compare_depth
  intro a
  exact le_rfl

end
end BasisSampling.Program.Minimize

-- ExplicitRule
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

lemma select_ok (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ i : Admissible I p r) (V : Square I p r) (v : Axis I p r → Row m)
    (x : Vec m) (y : Polar.Vector I p r) (he : valueOf v x = V.mulVec y) :
    Spacings.Select (tiles τ V) i y ((selectTree hm ho τ i v).answer x) := by
  let σ := orderedTile hm ho p r (orderedAt (scoreRow τ v) x)
  have hc : ∀ j, 0 ≤ (transform σ τ).mulVec (V.mulVec y) j := by
    rw [←he]
    exact tile_order hm ho hp τ v x
  rw [selectTree,compare_answer]
  change Spacings.Select (tiles τ V) i y
    ((Plan.ask (cap O τ σ v) (.leaf σ) (.leaf i)).answer x)
  rw [Plan.answer,cap_eq hm ho,he]
  split
  · rename_i h
    have hh : V.mulVec y ∈ cell σ τ :=
      (membership hm hp σ τ _).mpr ⟨hc,sub_nonneg.mp h⟩
    exact ⟨fun _ => hh,fun _ _ => hh⟩
  · rename_i h
    refine ⟨fun e => (e rfl).elim,fun j hj => ?_⟩
    have hh : V.mulVec y ∈ cell σ τ :=
      ⟨(show V.mulVec y ∈ cell j τ from hj).1,hc⟩
    exact (h (sub_nonneg.mpr (((membership hm hp σ τ _).mp hh).2))).elim

def directionTree (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (s : Bool) :=
  compareRows (firstBatch a) (fun t => selectTree hm ho τ i (propose O τ i c e a s t))

lemma direction_depth (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (s : Bool) :
    (directionTree hm ho τ i c e a s).depth ≤ 1 + n*n + d*d := by
  unfold directionTree
  conv_rhs => rhs; rw [←Fintype.card_fin d]
  exact compare_depth _ _ (fun t => select_depth hm ho _ _ _)

def explicitRule (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) : Rule τ c e where
  tree i s := directionTree hm ho τ i c e (twin d) s
  depth i s := (direction_depth hm ho _ _ _ _ _ _).trans (by
    unfold comparisonsNeeded; gcongr <;> omega)
  select i s x := by
    rw [directionTree,compare_answer]
    exact select_ok hm ho hp τ i (frame τ c) _ x _ (funext (propose_eq hm ho τ i c hd e _ s x))

end
end BasisSampling.Program.Minimize

-- RenamedTest
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {a b k n : ℕ} {α β : Type}

lemma renamed_bias (e : Fin a → Fin n) (u : Row a) :
    (renameRow e u).bias = u.bias := by
  simp [renameRow,Row.plus,Row.scalar,Row.linear,Row.project]

lemma renamed_coef (e : Fin a → Fin n) (u : Row a) (i : Fin n) :
    (renameRow e u).coef i = ∑ j, if e j = i then u.coef j else 0 := by
  simp [renameRow,Row.plus,Row.scalar,Row.linear,Row.project,mul_ite]

lemma renamed_score (e : Fin a → Fin n) (u : Row a) (x : Grid n b) :
    score (renameRow e u) x = score u (x ∘ e) := by
  simp only [score,renamed_bias,renamed_coef,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma renamed_abs {e : Fin a → Fin n} (he : Function.Injective e)
    (u : Row a) (i : Fin n) :
    |(renameRow e u).coef i| = ∑ j, if e j = i then |u.coef j| else 0 := by
  rw [renamed_coef]
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    simp [he.eq_iff]
  · push Not at hi
    simp [hi]

lemma renamed_variation {e : Fin a → Fin n} (he : Function.Injective e)
    (u : Row a) : variation (renameRow e u) = variation u := by
  simp only [variation,renamed_abs he]
  rw [sum_comm]
  simp

lemma renamed_test {e : Fin a → Fin n} (he : Function.Injective e)
    (u : Row a) (x : Grid n b) : test (renameRow e u) x = test u (x ∘ e) := by
  simp only [test,ambiguous,renamed_score,renamed_variation he]

lemma lift_test (u : Row n) (x : Grid (n+1) b) :
    test (liftRow u) x = test u (x ∘ Fin.succ) := by
  have hs : score (liftRow u) x = score u (x ∘ Fin.succ) := by
    rw [score,Fin.sum_univ_succ]
    simp [score,liftRow]
  have hv : variation (liftRow u) = variation u := by
    rw [variation,Fin.sum_univ_succ]
    simp [variation,liftRow]
  simp only [test,ambiguous,hs,hv]

end BasisSampling.Geometry.Exact.Binary.Plan

-- SequenceTest
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {a b k n : ℕ} {α β : Type}

lemma expand_probe {e : Fin a → Fin n} (he : Function.Injective e)
    (f : α → Plan n β) (t : Plan a α) (x : Grid n b) :
    (expand e f t).probe x = (t.probe (x ∘ e)).bind fun y => (f y).probe x := by
  induction t with
  | leaf w => rfl
  | ask u t s ht hs =>
    rw [expand,probe,probe,renamed_test he,ht,hs]
    cases test u (x ∘ e) with
    | none => rfl
    | some a => cases a <;> rfl

lemma chain_probe (e : Fin a ⊕ Fin k ≃ Fin n) (t : Plan a α) (f : α → Plan k β)
    (x : Grid n b) :
    (chain e t f).probe x = (t.probe (fun i => x (e (.inl i)))).bind
      fun y => (f y).probe (fun i => x (e (.inr i))) := by
  have hl : Function.Injective (fun i : Fin a => e (.inl i)) :=
    e.injective.comp Sum.inl_injective
  have hr : Function.Injective (fun i : Fin k => e (.inr i)) :=
    e.injective.comp Sum.inr_injective
  rw [chain,expand_probe hl]
  congr 1
  funext y
  rw [expand_probe hr]
  change ((f y).probe (fun i => x (e (.inr i)))).bind some = _
  cases (f y).probe (fun i => x (e (.inr i))) <;> rfl

lemma raise_probe (t : Plan n α) (x : Grid (n+1) b) :
    t.raise.probe x = t.probe (x ∘ Fin.succ) := by
  induction t with
  | leaf w => rfl
  | ask u t s ht hs => rw [raise,probe,probe,lift_test,ht,hs]

def half (x : Grid (n+1) b) :=
  test ((Row.project 0).minus (Row.scalar (1/2))) x

lemma blend_probe (t s : Plan n α) (x : Grid (n+1) b) :
    (blend t s).probe x = (half x).bind fun h =>
      (if h then t else s).probe (x ∘ Fin.succ) := by
  rw [blend,probe,half,raise_probe,raise_probe]
  cases test ((Row.project 0).minus (Row.scalar (1/2))) x with
  | none => rfl
  | some h => cases h <;> rfl

def successive (g : α → Grid n b → Option α) (i : α) :
    (l : ℕ) → Grid (n*l) b → Option α
  | 0, _ => some i
  | l+1, x =>
    let e := finSumFinEquiv.trans (finCongr (Nat.mul_succ n l).symm)
    (successive g i l (fun j => x (e (.inl j)))).bind fun y => g y (fun j => x (e (.inr j)))

theorem repeat_probe (f : α → Plan n α) (g : α → Grid n b → Option α)
    (hg : ∀ i x, (f i).probe x = g i x) (i : α) (l : ℕ) (x : Grid (n*l) b) :
    (repeatPlan f i l).probe x = successive g i l x := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [repeatPlan,chain_probe,ih,hg,successive]

end BasisSampling.Geometry.Exact.Binary.Plan

-- WalkEvaluator
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
variable {b : ℕ}

def readRanks {ι : Type} [Fintype ι] [LinearOrder ι]
    (v : ι → Row m) (x : Grid m b) : Option (ι → ℕ) :=
  (readTests (difference v) x (pairs ι) (fun _ => false)).map ranks

def selectAt (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) (x : Grid m b) : Option (Admissible I p r) :=
  (readRanks (scoreRow τ v) x).bind fun u =>
    let σ := orderedTile hm ho p r u
    (test (cap O τ σ v) x).map fun a => if a then σ else i

lemma scalar_probe {α : Type} (u : Row m) (x : Grid m b) (y z : α) :
    (Plan.ask u (.leaf y) (.leaf z)).probe x =
      (test u x).map fun h => if h then y else z := by
  rw [Plan.probe]
  cases test u x with
  | none => rfl
  | some h => cases h <;> rfl

lemma select_probe (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) (x : Grid m b) :
    (selectTree hm ho τ i v).probe x = selectAt hm ho τ i v x := by
  simp only [selectTree,compare_probe,scalar_probe,selectAt,readRanks,Option.bind_map,Function.comp_def]

def moveAt (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (s : Bool) (x : Grid (2*d) b) :=
  (readRanks (firstBatch (twin d)) x).bind fun t =>
    selectAt hm ho τ i (propose O τ i c e (twin d) s t) x

lemma move_probe (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (s : Bool) (x : Grid (2*d) b) :
    (directionTree hm ho τ i c e (twin d) s).probe x = moveAt hm ho τ i c e s x := by
  simp only [directionTree,compare_probe,select_probe,moveAt,readRanks,Option.bind_map,Function.comp_def]

def stepAt (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (i : Admissible I p r)
    (x : Grid (2*d+1+1) b) : Option (Admissible I p r) :=
  (half x).bind fun stay =>
    if stay then some i else
    (half (x ∘ Fin.succ)).bind fun s => moveAt hm ho τ i c e s ((x ∘ Fin.succ) ∘ Fin.succ)

lemma step_probe (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (i : Admissible I p r) (x : Grid (2*d+1+1) b) :
    ((explicitRule hm ho hp τ c hd e).advance i).probe x = stepAt hm ho τ c e i x := by
  rw [Rule.advance,blend_probe,stepAt]
  congr 1
  funext stay
  cases stay with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,if_false,blend_probe]
    congr 1
    funext s
    cases s <;> exact move_probe _ _ _ _ _ _ _ _

open BitsDraw Rare

theorem path_probe (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d)
    (x : Grid ((2*d+1+1)*stepsNeeded p (precise (encode p))) b) :
    (explicitRule hm ho hp τ c hd e).plan.probe x =
      successive (stepAt hm ho τ c e) (ref I p r) (stepsNeeded p (precise (encode p))) x :=
  repeat_probe _ _ (step_probe hm ho hp τ c hd e) _ _ _

end
end BasisSampling.Program.Minimize

-- ProposalBits
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def shiftBits (k : ℕ) := 28 + 6*k
def moveBits (k : ℕ) :=
  k*(rowBudget k+1+1) + k*(rowBudget k+shiftBits k+1) + 1

lemma slack_bits (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (S : Subsets n) :
    Fits (rowBudget (N p)) (querySlack O p S) := by
  simpa only [querySlack,rank_eq hm ho,slackQ] using slackQ_bits I p S

lemma query_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (i j : Axis I p r) :
    Fits (rowBudget (N p)) (queryCell O τ σ i j) :=
  ((changeQ_bits hm hp τ σ i j).mul (slack_bits hm ho p _).inv).mono (by omega)

lemma offset_bits (k : ℕ) (s : Bool) (i : Fin m) :
    (offset k s i).Bounded (shiftBits k) := by
  have ha : Fits 1 (if s then 2 else -2) := by split <;> first | exact Fits.two | exact Fits.two.neg
  exact (((Row.project_bits i).times (Fits.two.mul (width_size k))).plus
    (Row.Bounded.scalar ((ha.mul (width_size k)).sub (width_size k)))).mono
      (by unfold shiftBits; omega)

lemma interval_bits (a : Fin d → Fin m) (t : Fin d → ℕ) (i : Fin d) :
    (Spacings.interval a t i).Bounded 1 := by
  simp only [Spacings.interval,Spacings.projection]
  split
  · exact (Row.project_bits _).minus (Row.project_bits _)
  · exact (Row.project_bits _).minus (Row.Bounded.scalar (Fits.zero 0))

lemma propose_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (t : Fin d → ℕ) (i : Axis I p r) :
    (propose O τ σ c e a s t i).Bounded (moveBits (N p)) := by
  have h₁ := Row.linear_bits univ (queryCell O τ σ i)
    (fun j => Spacings.interval (fun k => a (.inl k)) t (e j))
    (fun j _ => query_bits hm ho hp τ σ i j) (fun _ _ => interval_bits _ _ _)
  have h₂ := Row.linear_bits univ (queryFrame O τ c i)
    (fun j => offset (N p) s (a (.inr (e j))))
    (fun j _ => query_bits hm ho hp τ (c j).1 i (c j).2) (fun _ _ => offset_bits _ _ _)
  refine (h₁.plus h₂).mono ?_
  rw [card_univ]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (axis_size I p r))
    (Nat.mul_le_mul_right _ (axis_size I p r))) _
end
end BasisSampling.Program.Minimize

-- ComparisonBits
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def valueBits (k : ℕ) := k*(0+moveBits k+1)
def capBits (k : ℕ) := k*(rowBudget k+valueBits k+1)+1
def testBits (k : ℕ) := 1 + (valueBits k+valueBits k+1) + capBits k

variable {v : Axis I p r → Row m}

lemma score_bits (τ : Admissible I p r) (hv : ∀ j, (v j).Bounded (moveBits (N p)))
    (i : Fin n) : (scoreRow τ v i).Bounded (valueBits (N p)) := by
  refine (Row.linear_bits (a:=0) _ _ _ (fun j _ => ?_) (fun j _ => hv j)).mono ?_
  · split <;> first | exact Fits.one 0 | exact Fits.zero 0
  · rw [card_univ]
    exact Nat.mul_le_mul_right _ (axis_size I p r)

lemma cap_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (hv : ∀ j, (v j).Bounded (moveBits (N p))) :
    (cap O τ σ v).Bounded (capBits (N p)) := by
  have hh (i : Axis I p r) :
      (Row.linear univ (changeQ σ τ i) v).Bounded (valueBits (N p)) := by
    refine (Row.linear_bits _ _ _ (fun j _ => changeQ_bits hm hp σ τ i j)
      (fun j _ => hv j)).mono ?_
    rw [card_univ]
    exact Nat.mul_le_mul_right _ (axis_size I p r)
  have hl := Row.linear_bits univ (fun j : Axis I p r => querySlack O p (pre σ.val j.val))
    (fun j => Row.linear univ (changeQ σ τ j) v) (fun j _ => slack_bits hm ho p _)
    (fun j _ => hh j)
  refine ((Row.Bounded.scalar (Fits.one 0)).minus hl).mono ?_
  rw [card_univ,zero_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (axis_size I p r)) _

theorem tests_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (t : Fin d → ℕ) :
    let y := propose O τ σ c e a s t
    (∀ i, (difference (firstBatch a) i).Bounded (testBits (N p))) ∧
    (∀ i, (difference (scoreRow τ y) i).Bounded (testBits (N p))) ∧
    (∀ z, (cap O τ z y).Bounded (testBits (N p))) := by
  intro y
  have hy : ∀ i, (y i).Bounded (moveBits (N p)) :=
    propose_bits hm ho hp τ σ c e a s t
  refine ⟨fun i => ?_,fun i => ?_,fun z => ?_⟩
  · exact ((Row.project_bits _).minus (Row.project_bits _)).mono (by unfold testBits; omega)
  · exact ((score_bits τ hy i.2).minus (score_bits τ hy i.1)).mono (by unfold testBits; omega)
  · exact (cap_bits hm ho hp τ z hy).mono (by unfold testBits; omega)
end
end BasisSampling.Program.Minimize

-- ReaderBits
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def readBits (m k q : ℕ) := k + q + m*(q+k+1) + 1

lemma digit_bits {k a : ℕ} (h : a ≤ 2^k) : Fits k (a:ℚ) := by
  constructor
  · simpa using h
  · simpa using Nat.one_le_two_pow (n:=k)

lemma abs_bits {q : ℕ} {u : ℚ} (h : Fits q u) : Fits q |u| := by
  rcases le_total 0 u with hz|hz
  · rwa [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz]
    exact h.neg

lemma read_bits {k q : ℕ} {u : Row m} (hu : u.Bounded q) (x : Grid m (2^k)) :
    Fits (readBits m k q) (Binary.score u x) ∧ Fits (readBits m k q) (variation u) := by
  have ha := Fits.sum univ (fun j => u.coef j * ((x j).val:ℚ))
    (fun j _ => (hu.2 j).mul (digit_bits (x j).isLt.le))
  have hb := Fits.sum univ (fun j => |u.coef j|) (fun j _ => abs_bits (hu.2 j))
  rw [card_univ,Fintype.card_fin] at ha hb
  refine ⟨((digit_bits (le_refl (2^k))).mul hu.1).add ha,hb.mono ?_⟩
  have h := Nat.mul_le_mul_left m (show q+1 ≤ q+k+1 by omega)
  unfold readBits
  omega

lemma half_bits (m : ℕ) :
    ((Row.project (0 : Fin (m+1))).minus (Row.scalar (1/2))).Bounded 2 :=
  (Row.project_bits _).minus (Row.Bounded.scalar ((Fits.one 0).div Fits.two))

lemma test_poly : Stream.Bounded testBits := by
  have h := Stream.Bounded.arg
  have r : Stream.Bounded rowBudget := (h.add (h.mul (h.add (.const 1)))).add (.const 1)
  have s : Stream.Bounded shiftBits := (Stream.Bounded.const 28).add ((Stream.Bounded.const 6).mul h)
  have a : Stream.Bounded moveBits := ((h.mul ((r.add (.const 1)).add (.const 1))).add
    (h.mul ((r.add s).add (.const 1)))).add (.const 1)
  have b : Stream.Bounded valueBits := h.mul (((Stream.Bounded.const 0).add a).add (.const 1))
  have c : Stream.Bounded capBits := (h.mul ((r.add b).add (.const 1))).add (.const 1)
  exact ((Stream.Bounded.const 1).add ((b.add b).add (.const 1))).add c

lemma read_poly {f g h : ℕ → ℕ} (hf : Stream.Bounded f)
    (hg : Stream.Bounded g) (hh : Stream.Bounded h) :
    Stream.Bounded (fun i => readBits (f i) (g i) (h i)) :=
  ((hg.add hh).add (hf.mul ((hh.add hg).add (.const 1)))).add (.const 1)
end
end BasisSampling.Program.Minimize

-- FirstRequest
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
open BitsDraw Rare

lemma half_unread (x : Grid (m+1) 1) : Plan.half x = none := by
  have hx : ∀ i, (x i).val = 0 := fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (x i).isLt)
  unfold Plan.half test
  apply if_pos
  norm_num [ambiguous,variation,Binary.score,Row.minus,Row.plus,Row.times,Row.scalar,Row.project,hx,
    apply_ite abs]

lemma first_unread (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (i : Admissible I p r)
    (l : ℕ) (hl : 0 < l) (x : Grid ((2*d+1+1)*l) 1) :
    successive (stepAt hm ho τ c e) i l x = none := by
  cases l with
  | zero => omega
  | succ l =>
    simp only [successive,stepAt,half_unread,Option.bind_none]
    cases successive (stepAt hm ho τ c e) i l _ <;> rfl

theorem plan_unread (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) :
    (explicitRule hm ho hp τ c hd e).plan.probe (Plan.start _) = none := by
  rw [path_probe]
  exact first_unread hm ho τ c e _ _ (by unfold stepsNeeded inverseGap N; positivity) _
end
end BasisSampling.Program.Minimize

-- CounterPower
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def capacity (k L : ℕ) := (L+2)^(2*k)
lemma cap_bounded (k : ℕ) : Bounded (capacity k) :=
  (Bounded.arg.add (.const 2)).pow _

lemma accommodates : ∃ k, ∀ L, work L ≤ capacity k L := by
  obtain ⟨a,b,h⟩ := work_bound
  refine ⟨a+b, fun L => (h L).trans ?_⟩
  have ha : a ≤ (L+2)^a :=
    (@Nat.lt_two_pow_self a).le.trans (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.mul_le_mul ha (Nat.pow_le_pow_left (show L+1 ≤ L+2 by omega) b)).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

def growTime : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,L => growTime k L +
    (Rare.price (L+2) (capacity k L) + Rare.price (L+2) ((L+2)*capacity k L))

lemma grow_poly (k : ℕ) : Bounded (growTime k) := by
  induction k with
  | zero => exact Bounded.const 1
  | succ k ih =>
    have h := Bounded.arg.add (.const 2)
    have t := ((Bounded.const 4).mul h).add (.const 4)
    exact ih.add (((t.mul (cap_bounded k)).add (.const 1)).add
      ((t.mul (h.mul (cap_bounded k))).add (.const 1)))

def prime : Atomic 3 := fun _ _ _ => (![.push false,.keep,.keep,.keep],.wait)
def growState (k : ℕ) (x : Bits) :=
  four (marks (capacity k x.length)) (padded x) [] [] [] false

lemma grow_block (k : ℕ) : ∃ (Q : Type) (_ : Fintype Q) (U : Block 3 Q),
    ∀ (O : Oracle) (x : Bits), Exec U O (buffer (padded x) false []) (growState k x)
      (growTime k x.length) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,atom prime,fun O x => ?_⟩
    apply exec_atom
    intro w
    refine store_eq ?_ rfl rfl rfl
    intro i; fin_cases i <;> rfl
  | succ k ih =>
    obtain ⟨Q,hQ,U,hU⟩ := ih
    refine ⟨_,inferInstance,seqBlock U raiseCube, fun O x => ?_⟩
    have hg := timesExec O true (capacity k x.length) (padded x)
    have hh := timesExec O false ((padded x).length*capacity k x.length) (padded x)
    have he : (padded x).length = x.length+2 := rfl
    rw [he] at hg hh
    rw [show (x.length+2)*((x.length+2)*capacity k x.length) =
      capacity (k+1) x.length by unfold capacity; rw [Nat.mul_succ,pow_add]; ring] at hh
    exact (hU O x).then_do (hg.then_do hh)
end Stream
end
end BasisSampling.Program

-- BootGrid
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def prepare : Atomic 3 := fun _ _ _ => (![.keep,.push false,.keep,.keep],.wait)
def request : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.push true],.wait)

lemma prepare_one (O : Oracle) (x : Bits) :
    Exec (atom prepare) O (buffer x false []) (buffer (false::x) false []) 1 := by
  apply exec_atom
  intro w
  refine store_eq ?_ rfl rfl rfl
  intro i; fin_cases i <;> rfl

lemma request_one (O : Oracle) (x : Bits) (m : ℕ) :
    Exec (atom request) O (four (marks m) x [] [] [] false)
      (state x false m []) 1 := by
  apply exec_atom
  intro w
  refine store_eq ?_ rfl rfl rfl
  intro i; fin_cases i <;> rfl

def bootTime (k L : ℕ) := 2+(growTime k L+(2+1))

lemma boot_poly (k : ℕ) : Bounded (bootTime k) :=
  (Bounded.const 2).add ((grow_poly k).add (.const 3))

theorem boot (k : ℕ) : ∃ (Q : Type) (_ : Fintype Q) (H : Block 3 Q),
    ∀ (O : Oracle) (x : Bits), Exec H O (buffer x false [])
      (state x false (capacity k x.length) []) (bootTime k x.length) := by
  obtain ⟨Q,hQ,U,hU⟩ := grow_block k
  refine ⟨_,inferInstance,seqBlock (twice prepare)
    (seqBlock U (seqBlock (twice strip) (atom request))),fun O x => ?_⟩
  let m := capacity k x.length
  have ha := (prepare_one O x).then_do (prepare_one O (false::x))
  have hb := (stripExec O (marks m) (false::x)).then_do (stripExec O (marks m) x)
  exact ha.then_do ((hU O x).then_do (hb.then_do (request_one O x m)))

end Stream
end
end BasisSampling.Program

-- SpareDigits
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {a b n : ℕ} {α : Type}

def extra (h : a ≤ n) : Fin a ⊕ Fin (n-a) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

def reserve (t : Plan a α) (h : a ≤ n) : Plan n α :=
  chain (extra h) t (fun i => leaf i)

lemma reserve_depth (t : Plan a α) (h : a ≤ n) : (t.reserve h).depth ≤ t.depth :=
  depth_chain (extra h) t (fun i => leaf i) (l:=0) le_rfl (fun _ => le_rfl)

lemma reserve_probe (t : Plan a α) (h : a ≤ n) (x : Grid n b) :
    (t.reserve h).probe x = t.probe (fun i => x (Fin.castLE h i)) := by
  rw [reserve,chain_probe]
  change ((t.probe (fun i => x (Fin.castLE h i))).bind fun i => some i) = _
  cases t.probe (fun i => x (Fin.castLE h i)) <;> rfl

theorem reserve_law [Fintype α] (t : Plan a α) (h : a ≤ n) :
    (t.reserve h).chance = t.chance := by
  classical
  funext w
  rw [reserve,chance_chain]
  have hs (i : α) : (leaf (n:=n-a) i).chance w = if i = w then 1 else 0 := by
    by_cases hw : i = w <;> simp [chance,region,answer,hw,vol,measureReal_def,unit_measure]
  simp [hs]

end BasisSampling.Geometry.Exact.Binary.Plan

-- BootCost
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def Holds (k : ℕ) := ∀ L, work L ≤ capacity k L

def allowance (k a b c L : ℕ) :=
  2*bootTime k L + 2 + (a+1)*((L+(work L+2*capacity k L)+1)^(b+1+1)*c)

lemma allowance_poly (k a b c : ℕ) : Bounded (allowance k a b c) := by
  have h := (Bounded.arg.add (work_bound.add ((Bounded.const 2).mul (cap_bounded k)))).add (.const 1)
  exact (((Bounded.const 2).mul (boot_poly k)).add (.const 2)).add
    ((Bounded.const (a+1)).mul ((h.pow (b+1+1)).mul (.const c)))

variable {k m L : ℕ} {α : Type}

lemma room (hk : Holds k) {t : Plan m α} (ht : t.threshold ≤ work L) :
    m ≤ capacity k L := by
  have h := ht.trans (hk L)
  unfold threshold at h
  omega

lemma reserved_cost (k a b : ℕ) : ∃ A B, ∀ {m : ℕ} {α : Type}
    (t : Plan m α) (L : ℕ) (h : m ≤ capacity k L), t.threshold ≤ work L →
      priceTree (t.reserve h) L (b+1) (bootTime k L) ((a:ℝ)+1) ≤ (poly A B L : ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (priceFactor (b+1))
  obtain ⟨A,B,h⟩ := (allowance_poly k a b c).majorant
  refine ⟨A,B,fun t L hr ht => le_trans ?_ (Nat.cast_le.mpr (h L))⟩
  have hn := factor_nn (b+1)
  have he : (t.reserve hr).threshold ≤ work L + 2*capacity k L :=
    Nat.add_le_add_right ((reserve_depth t hr).trans ((Nat.le_add_right _ _).trans ht)) _
  unfold priceTree allowance
  push_cast
  gcongr
  exact_mod_cast he

lemma bare {t : Plan m α} (ht : t.probe (Plan.start m) = none)
    {n : ℕ} (h : m ≤ n) : (t.reserve h).probe (Plan.start n) = none := by
  rw [reserve_probe]
  exact ht
end Stream
end
end BasisSampling.Program

-- BootDraw
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {k n m : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q : Type}

def Continues (F : Block 3 Q) (t : Plan m (Admissible I p r)) (a b : ℕ) :=
  ∃ L : Layout m, L.live (k:=0) (Plan.start m) = state (encode p) false m [] ∧
    Refinement F (ask I) t L finished (encode p).length (b+1) ((a:ℝ)+1)

theorem boot_draw (F : Block 3 Q) (k a b : ℕ) : ∃ (R : Type) (_ : Fintype R)
    (H : Block 3 R) (A B : ℕ), ∀ {n m : ℕ} {I : Subsets n → Prop}
    {p : Fin n → ℚ} {r : Order n} (t : Plan m (Admissible I p r))
    (h : m ≤ capacity k (encode p).length),
    t.threshold ≤ work (encode p).length → t.probe (Plan.start m) = none →
    Continues F (t.reserve h) a b →
    Draw (sample H F) (ask I) (encode p) false t.chance (poly A B (encode p).length) := by
  obtain ⟨R,hR,H,hH⟩ := boot k
  obtain ⟨A,B,hAB⟩ := reserved_cost k a b
  refine ⟨R,hR,H,A,B,?_⟩
  intro n m I p r t h ht he hc
  obtain ⟨L,hL,hF⟩ := hc
  have hv : Ended (t.reserve h) L finished 0 (Plan.start _)
      (state (encode p) false (capacity k (encode p).length) []) := by
    rw [Ended,bare he h]
    exact hL.symm
  rw [←reserve_law t h]
  intro z f hf
  let g (i : Admissible I p r) := f i.val
  have hg : ∀ i y, finished i y → masksOut f y (g i) := by
    rintro i _ ⟨b,rfl⟩
    exact ⟨i.val,b,rfl,rfl⟩
  have hh := sample_tree (z:=z) (g:=g) (by positivity) (fun i => hf i.val) hg
    (hH (ask I) (encode p)) hv hF
  apply hh.increase
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hAB t _ h ht) (fee_nonneg z)) _
end Stream
end
end BasisSampling.Program

-- GridAdvance
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {m n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}

def Status (L : Layout m) {k : ℕ} (x : Prefix m k) (s : Store 3) :
    Option (Admissible I p r) → Prop
  | none => s = L.live x
  | some i => ∃ v, s = ready i.val v

def Advances (F : Block 3 Q) (w : ∀ k, Prefix m k → Option (Admissible I p r))
    (a b : ℕ) :=
  ∃ L : Layout m, L.live (k:=0) (Plan.start m) = state (encode p) false m [] ∧
    ∀ k (i : Prefix m k), w k i = none → ∀ j : Fin (2^m),
    ∃ (s : Store 3) (t : ℕ), Exec F (ask I) (L.read i j) s t ∧
      Status L (k:=k+1) (child i (L.digits j)) s (w (k+1) (child i (L.digits j))) ∧
      2*(2*m+1) + 2*t + 2 ≤ poly a b ((encode p).length+k)

lemma status_done (L : Layout m) {k : ℕ} (x : Prefix m k) (s : Store 3)
    (t : Plan m (Admissible I p r)) (hs : Status L x s (t.probe x)) :
    Ended t L finished k x s := by
  unfold Ended
  cases h : t.probe x with
  | none => rw [h] at hs; exact hs
  | some i =>
    rw [h] at hs
    obtain ⟨v,rfl⟩ := hs
    exact ⟨rfl,v,rfl⟩

lemma suffices_advance {F : Block 3 Q} {a b : ℕ}
    (t : Plan m (Admissible I p r))
    (w : ∀ k, Prefix m k → Option (Admissible I p r))
    (hw : ∀ k (i : Prefix m k), t.probe i = w k i)
    (h : Advances F w a b) : Continues F t a b := by
  obtain ⟨L,hL,hF⟩ := h
  refine ⟨L,hL,?_⟩
  intro k i hi j
  rw [hw] at hi
  obtain ⟨s,v,he,hs,hv⟩ := hF k i hi j
  refine ⟨s,v,he,?_,?_⟩
  · apply status_done
    exact (congrArg (Status L (k:=k+1) (child i (L.digits j)) s)
      (hw (k+1) (child i (L.digits j)))).mpr hs
  · unfold rollCost stagePrice
    unfold poly at hv
    exact_mod_cast hv
end Stream
end
end BasisSampling.Program

-- RunPath
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
open BitsDraw Rare _root_.BasisSampling.Program.Stream
variable {k a b : ℕ} {Q R S : Type}

def dimension (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  (free I p r).card

def enumeration (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Axis I p r ≃ Fin (dimension I p r) :=
  ((free I p r).orderIsoOfFin rfl).toEquiv.symm

abbrev widthOf (p : Fin n → ℚ) (d : ℕ) :=
  (2*d+1+1)*stepsNeeded p (precise (encode p))

def runPath (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d)
    (h : widthOf p d ≤ capacity k (encode p).length)
    (l : ℕ) (x : Prefix (capacity k (encode p).length) l) :=
  successive (stepAt hm ho τ c e) (ref I p r) (stepsNeeded p (precise (encode p)))
    (fun i => x (Fin.castLE h i))

lemma runPath_ok (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hc : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (h : widthOf p d ≤ capacity k (encode p).length)
    (l : ℕ) (x : Prefix (capacity k (encode p).length) l) :
    ((explicitRule hm ho hp τ c hc e).plan.reserve h).probe x =
      runPath hm ho τ c e h l x := by
  exact (reserve_probe (explicitRule hm ho hp τ c hc e).plan h x).trans
    (path_probe hm ho hp τ c hc e _)

lemma runPath_advance {F : Block 3 Q} (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hc : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (h : widthOf p d ≤ capacity k (encode p).length)
    (hf : Advances F (runPath hm ho τ c e h) a b) :
    Continues F ((explicitRule hm ho hp τ c hc e).plan.reserve h) a b :=
  suffices_advance _ _ (runPath_ok hm ho hp τ c hc e h) hf
end
end BasisSampling.Program.Minimize

-- ThreePrograms
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
open AtlasA BitsDraw Rare _root_.BasisSampling.Program.Stream
variable {k a b : ℕ} {Q R S : Type}

def Tasks (F : Block 3 Q) (U : Block 3 R) (P : Block 3 S) (k a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hn : 0 < n) (hm : matroid I)
    (hp : Promised I p) (r : Order n) (hr : MaxChain I p r) :=
  let τ := ref I p r
  let c := condition hm (independence_ok I) τ
  let hc := conditioned hn hm (independence_ok I) hp hr τ
  let z := counted hm hp hr τ c hc.1 hc.2.1
  let x := encode p
  let e := enumeration I p r
  (∃ h : widthOf p (dimension I p r) ≤ capacity k x.length,
    Advances F (runPath hm (independence_ok I) τ c e h) a b) ∧
  ∃ (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let t := z.table hm hp hr (precise x) xs hu hall
    ∃ (y : Bits) (v : Bool) (s d : ℕ),
      Exec U (ask I) (buffer x false []) (state y v t.bits []) s ∧
      Decoder P (ask I) t y v d ∧ Scale (x.length+2) K s ∧ Scale (x.length+2) K d

theorem reduce_to_three [Fintype Q] [Fintype R] [Fintype S]
    (F : Block 3 Q) (U : Block 3 R) (P : Block 3 S) (k a b K : ℕ)
    (h : ∀ n (hn : 0 < n) (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p),
      Tasks F U P k a b K I p hn hm hp (orderOf (independence I) p)
        (order_maximal hn hm (independence_ok I) hp)) :
    Atlas500.GroupC.TCS2861 := by
  obtain ⟨V,hV,H,A,B,hAB⟩ := boot_draw F k a b
  apply Polar.reduce_to_executions (BitsDraw.sample H F) U P A B K
  intro n hn I p hm hp
  have ho := independence_ok I
  have ht := h n hn I p hm hp
  have he : Tasks F U P k a b K I p hn hm hp (chainOrder I p) (maximal_order hm hp) := by
    have change_order (r t : Order n) (hr : MaxChain I p r) (ht' : MaxChain I p t)
        (he : r = t) : Tasks F U P k a b K I p hn hm hp r hr →
          Tasks F U P k a b K I p hn hm hp t ht' := by
      subst t
      exact id
    exact change_order _ _ _ _ (order_eq hn hm ho hp) ht
  let r := chainOrder I p
  let τ := ref I p r
  let hr := maximal_order hm hp
  let c := condition hm ho τ
  let e := enumeration I p r
  have hc := conditioned hn hm ho hp hr τ
  let G := explicitRule hm ho hp τ c hc.1 e
  obtain ⟨⟨hw,hf⟩,xs,hu,hall,hh⟩ := he
  refine ⟨c,hc.1,hc.2.1,xs,hu,hall,?_,hh⟩
  have hdraw := hAB G.plan hw G.work_le
    (plan_unread hm ho hp τ c hc.1 e)
    (runPath_advance hm ho hp τ c hc.1 e hw hf)
  rw [G.plan_law hm hp hr hc.1 hc.2.1] at hdraw
  exact hdraw
end
end BasisSampling.Program.Minimize

-- FreshDigits
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def fresh (m : ℕ) : Digits m := finFunctionFinEquiv.symm
def unpackBit (v : Fin 2) : Bool := decide (v.val = 1)
def bitRow {m : ℕ} (u : Grid m 2) := List.ofFn (fun j => unpackBit (u j))

lemma row_length {m : ℕ} (u : Grid m 2) : (bitRow u).length = m := List.length_ofFn

lemma word_of_row {m : ℕ} (u : Grid m 2) (x : Bits) :
    word m (finFunctionFinEquiv u).val x = bitRow u ++ x := by
  induction m generalizing x with
  | zero => simp [word,bitRow]
  | succ m ih =>
    let v : Grid m 2 := fun i => u i.castSucc
    have hu : (finFunctionFinEquiv u).val =
        (finFunctionFinEquiv v).val + (u (Fin.last m)).val * 2^m := by
      rw [finFunctionFinEquiv_apply,Fin.sum_univ_castSucc,finFunctionFinEquiv_apply]
      rfl
    have hb : bitRow u = bitRow v ++ [unpackBit (u (Fin.last m))] := by
      rw [bitRow,List.ofFn_succ',List.concat_eq_append]
      rfl
    rw [hb,List.append_assoc,List.singleton_append,←ih,hu,word]
    have hv := (finFunctionFinEquiv v).isLt
    have hh := (u (Fin.last m)).isLt
    rcases show (u (Fin.last m)).val = 0 ∨ (u (Fin.last m)).val = 1 by omega with hz|ho
    · simp only [unpackBit,hz,zero_mul,add_zero,if_pos hv]
      rfl
    · simp [ho,unpackBit]

theorem fresh_word {m : ℕ} (i : Fin (2^m)) :
    word m i.val [] = bitRow (fresh m i) := by
  simpa only [fresh,Equiv.apply_symm_apply,List.append_nil] using word_of_row (fresh m i) []
end Stream
end
end BasisSampling.Program

-- SavedBits
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {m k : ℕ}

def history : (k : ℕ) → Prefix m k → Bits
  | 0,_ => []
  | k+1,x =>
    let z := (refineGrid m (2^k)).symm x
    history k z.1 ++ bitRow z.2

lemma history_next (x : Prefix m k) (v : Grid m 2) :
    history (k+1) (child x v) = history k x ++ bitRow v := by
  change history (k+1) (refineGrid m (2^k) (x,v)) = _
  let e := refineGrid m (2^k)
  change history k (e.symm (e (x,v))).1 ++ bitRow (e.symm (e (x,v))).2 = _
  rw [Equiv.symm_apply_apply]

lemma history_length (x : Prefix m k) : (history k x).length = k*m := by
  induction k with
  | zero => simp [history]
  | succ k ih =>
    rw [history,List.length_append,ih,row_length,Nat.succ_mul]

def saved (y : Bits) (x : Prefix m k) := y ++ history k x

def memory (y : Bits) (m : ℕ) : Layout m where
  digits := fresh m
  payload _ x := saved y x
  reply _ _ := false

lemma memory_start (y : Bits) (m : ℕ) :
    (memory y m).live (k:=0) (Plan.start m) = state y false m [] := by
  simp [Layout.live,memory,saved,history]

lemma memory_read (y : Bits) (x : Prefix m k) (i : Fin (2^m)) :
    (memory y m).read x i = state (saved y x) false 0 (bitRow (fresh m i)) := by
  simp only [Layout.read,memory,fresh_word]

lemma memory_next (y : Bits) (x : Prefix m k) (v : Grid m 2) :
    (memory y m).live (k:=k+1) (child x v) = state (saved y x ++ bitRow v) false m [] := by
  unfold Layout.live memory
  simp only [saved,List.append_assoc,history_next]
end Stream
end
end BasisSampling.Program

-- JoinWords
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def flagOff : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.pop],.wait)
def takeNext (b : Bool) : Atomic 3 := fun x _ _ =>
  let t := Edit.push ((x (if b then 1 else 2)).getD false)
  (if b then ![.keep,.pop,.keep,t] else ![.keep,.keep,.pop,t],.wait)
def activeRow (b : Bool) := nonempty (if b then 1 else 2)
def removeRow (b : Bool) := loop (activeRow b) (atom (takeNext b))
def joinRows := seqBlock (atom flagOff)
  (seqBlock (removeRow true) (seqBlock (removeRow false) backAll))
def joinTime (n m : ℕ) := 4*(n+m)+4

def loading (b : Bool) (x y v : Bits) : Store 3 :=
  if b then four [] x y v [] false else four [] [] x v [] false

variable (O : Oracle)

lemma off_exec (x y : Bits) :
    Exec (atom flagOff) O (state x false 0 y) (four [] x y [] [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma take_exec (b : Bool) (i : Bool) (x y v : Bits) :
    Exec (atom (takeNext b)) O (loading b (i::x) y v) (loading b x y (i::v)) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases b <;> rfl)
  intro j; fin_cases j <;> cases b <;> rfl

lemma take_iter (b : Bool) (x y v : Bits) :
    Iter (activeRow b) (atom (takeNext b)) O (loading b x y v)
      (loading b [] y (x.reverse++v)) (2*x.length+1) := by
  induction x generalizing v with
  | nil => exact .stop (fun _ => by cases b <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g:=activeRow b) (fun _ => by cases b <;> rfl)
      (take_exec O b i x y v) (ih (i::v))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h

theorem join_exec (x y : Bits) :
    Exec joinRows O (state x false 0 y) (buffer (x++y) false [])
      (joinTime x.length y.length) := by
  have ha := (take_iter O true x y []).exec
  simp only [List.append_nil] at ha
  have hb := (take_iter O false y [] x.reverse).exec
  have hc := (backIter O true [] [] [] (y.reverse++x.reverse)).exec
  simp only [List.length_append,List.length_reverse,List.reverse_append,
    List.reverse_reverse,List.append_nil] at hc
  rw [show joinTime x.length y.length = 1+((2*x.length+1)+
    ((2*y.length+1)+(2*(y.length+x.length)+1))) by unfold joinTime; omega]
  exact (off_exec O x y).then_do (ha.then_do (hb.then_do hc))
end Stream
end
end BasisSampling.Program

-- JoinCost
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def inputBound (r L : ℕ) := L + (L+1)*capacity r L
def stageBound (r a b L : ℕ) :=
  2*(2*capacity r L+1) + 2*(4*inputBound r L+4+poly a b (L+1)) + 2

lemma input_poly (r : ℕ) : Bounded (inputBound r) :=
  Bounded.arg.add ((Bounded.arg.add (.const 1)).mul (cap_bounded r))

lemma stage_poly (r a b : ℕ) : Bounded (stageBound r a b) := by
  have two := Bounded.const 2
  have t := two.mul ((two.mul (cap_bounded r)).add (.const 1))
  have p := (Bounded.const (a+1)).mul
    (((Bounded.arg.add (.const 1)).add (.const 1)).pow (b+1))
  exact (t.add (two.mul ((((Bounded.const 4).mul (input_poly r)).add (.const 4)).add p))).add (.const 2)

lemma length_saved {m k : ℕ} (y : Bits) (i : Prefix m k) :
    (saved y i).length = y.length + k*m := by
  rw [saved,List.length_append,history_length]

lemma stage_cost {r a b k t : ℕ} (y : Bits) (i : Prefix (capacity r y.length) k)
    (ht : t ≤ poly a b (y.length+k+1)) :
    let m := capacity r y.length
    2*(2*m+1) + 2*(joinTime (saved y i).length m + t) + 2 ≤ stageBound r a b (y.length+k) := by
  have hm : capacity r y.length ≤ capacity r (y.length+k) := by
    unfold capacity
    gcongr
    omega
  have hg : (saved y i).length + capacity r y.length ≤ inputBound r (y.length+k) := by
    rw [length_saved,add_assoc,←Nat.succ_mul]
    unfold inputBound
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hm)
  unfold stageBound joinTime
  dsimp only
  omega

variable {m k : ℕ} (O : Oracle)
theorem join_saved (y : Bits) (i : Prefix m k) (j : Fin (2^m)) :
    Exec joinRows O ((memory y m).read i j)
      (buffer (saved (k:=k+1) y (child i (fresh m j))) false [])
      (joinTime (saved y i).length m) := by
  rw [memory_read]
  have h := join_exec O (saved y i) (bitRow (fresh m j))
  rw [row_length] at h
  simpa only [saved,history_next,List.append_assoc] using h
end Stream
end
end BasisSampling.Program

-- SingleWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {m n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}

def Returns (x : Bits) (m : ℕ) (s : Store 3) : Option (Admissible I p r) → Prop
  | none => s = state x false m []
  | some i => ∃ v, s = ready i.val v

def OnWord (T : Block 3 Q) (w : ∀ k, Prefix m k → Option (Admissible I p r))
    (a b : ℕ) :=
  ∀ k (i : Prefix m (k+1)), ∃ (s : Store 3) (t : ℕ),
    let y := saved (encode p) i
    Exec T (ask I) (buffer y false []) s t ∧
      Returns y m s (w (k+1) i) ∧ t ≤ poly a b ((encode p).length+k+1)

lemma returns_status {k : ℕ} (y : Bits) (i : Prefix m k) (s : Store 3)
    {z : Option (Admissible I p r)} (hz : Returns (saved y i) m s z) :
    Status (memory y m) i s z := by
  cases z <;> exact hz

theorem word_advance (T : Block 3 Q) (l a b : ℕ) : ∃ A B, ∀ {n : ℕ}
    {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    (w : ∀ k, Prefix (capacity l (encode p).length) k → Option (Admissible I p r)),
    OnWord T w a b → Advances (seqBlock joinRows T) w A B := by
  obtain ⟨A,B,hAB⟩ := (stage_poly l a b).majorant
  refine ⟨A,B,?_⟩
  intro n I p r w hw
  let m := capacity l (encode p).length
  refine ⟨memory (encode p) m,memory_start _ _,?_⟩
  intro k i _ j
  let v : Prefix m (k+1) := child i (fresh m j)
  obtain ⟨s,t,he,hs,ht⟩ := hw k v
  refine ⟨s,_,(join_saved (ask I) (encode p) i j).then_do he,
    returns_status (k:=k+1) (encode p) v s hs,?_⟩
  exact (stage_cost (encode p) i ht).trans (hAB _)
end Stream
end
end BasisSampling.Program

-- TrialWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Polar

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}
    {ν : Admissible I p r → ℝ} {a b k : ℕ}

def tag (b : Bool) : Atomic 3 := fun _ _ _ => (![.keep,.push b,.keep,.keep],.wait)
def beginRare (T : Block 3 Q) := seqBlock (atom (tag false)) T
def tryRare (T : Block 3 Q) := seqBlock joinRows (seqBlock (atom (tag true)) T)

lemma tag_exec (O : Oracle) (x : Bits) (b : Bool) :
    Exec (atom (tag b)) O (buffer x false []) (buffer (b::x) false []) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

def decode (t : Table ν) (i : ℕ) :=
  if i < t.size then some (t.select i) else none

def OnTrial (T : Block 3 Q) (t : Table ν) (k : ℕ) :=
  let x := encode p
  let L := x.length + 2
  (∃ s, Exec T (ask I) (buffer (false::x) false []) (state x false t.bits []) s ∧ Scale L k s) ∧
  ∀ i : Fin (2^t.bits), ∃ (s : Store 3) (v : ℕ),
    Exec T (ask I) (buffer (true::(x ++ bitRow (fresh t.bits i))) false []) s v ∧
      Returns x t.bits s (decode t i.val) ∧ Scale L k v

set_option maxRecDepth 3000 in
lemma cost_rare (L W k : ℕ) (hw : Scale (L+2) 624 W) :
    Scale (L+2) (max k 630 + 2) (joinTime L W + (1 + 2^(k*(L+2)^2))) := by
  have hL : 1 ≤ L+2 := by omega
  have hl : Scale (L+2) 1 L := (Scale.self hL).weaken (by omega)
  have hj₀ := ((Scale.small hL 4).mul (hl.add hL hw)).add hL (Scale.small hL 4)
  have hj : Scale (L+2) 630 (joinTime L W) := hj₀.mono (by decide)
  have hc : Scale (L+2) (max k 630 + 1) (1 + 2^(k*(L+2)^2)) :=
    (Scale.one.add hL (Scale.expo (le_refl (k*(L+2)^2)))).mono (by omega)
  exact (hj.add hL hc).mono (by omega)
end Stream
end
end BasisSampling.Program

-- TrialRun
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Polar

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}
    {ν : Admissible I p r → ℝ} {a b k : ℕ}

theorem run_trial {T : Block 3 Q} {t : Table ν}
    (ht : OnTrial T t k) (hw : Scale ((encode p).length+2) 624 t.bits) :
    let x := encode p
    ∃ (s d : ℕ), Exec (beginRare T) (ask I) (buffer x false []) (state x false t.bits []) s ∧
      Decoder (tryRare T) (ask I) t x false d ∧
      Scale (x.length+2) (max k 630+2) s ∧ Scale (x.length+2) (max k 630+2) d := by
  intro x
  obtain ⟨⟨s,hs,hb⟩,ha⟩ := ht
  have hc := cost_rare x.length t.bits k hw
  refine ⟨1+s,_,(tag_exec _ _ false).then_do hs,?_,hc.weaken ?_,hc⟩
  · intro j hj
    let i : Fin (2^t.bits) := ⟨j,hj⟩
    obtain ⟨z,v,he,hr,hv⟩ := ha i
    have hu := join_exec (ask I) x (word t.bits i.val [])
    have hp : (word t.bits i.val []).length = t.bits := by rw [fresh_word,row_length]
    rw [hp] at hu
    rw [←fresh_word] at he
    have hg := hu.then_do ((tag_exec _ _ true).then_do he)
    refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left hv _) _,?_⟩
    change Returns x t.bits z (decode t j) at hr
    rw [decode] at hr
    split
    · rename_i h
      rw [if_pos h] at hr
      obtain ⟨w,rfl⟩ := hr
      exact ⟨w,hg⟩
    · rename_i h
      rw [if_neg h] at hr
      change z = _ at hr
      exact hr ▸ hg
  · exact (Nat.add_le_add_left hb _).trans (Nat.le_add_left _ _)
end Stream
end
end BasisSampling.Program

-- WordPrograms
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
open BitsDraw Rare _root_.BasisSampling.Program.Stream
variable {k a b : ℕ} {Q R S : Type}

def WordTasks (F : Block 3 Q) (T : Block 3 R) (k a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hn : 0 < n) (hm : matroid I)
    (hp : Promised I p) (r : Order n) (hr : MaxChain I p r) :=
  let τ := ref I p r
  let c := condition hm (independence_ok I) τ
  let hc := conditioned hn hm (independence_ok I) hp hr τ
  let z := counted hm hp hr τ c hc.1 hc.2.1
  let x := encode p
  let e := enumeration I p r
  (∀ h : widthOf p (dimension I p r) ≤ capacity k x.length,
    OnWord F (runPath hm (independence_ok I) τ c e h) a b) ∧
  ∃ (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    OnTrial T (z.table hm hp hr (precise x) xs hu hall) K

theorem reduce_to_words [Fintype Q] [Fintype R]
    (F : Block 3 Q) (T : Block 3 R) (k a b K : ℕ) (hk : Holds k)
    (h : ∀ n (hn : 0 < n) (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p),
      WordTasks F T k a b K I p hn hm hp (orderOf (independence I) p)
        (order_maximal hn hm (independence_ok I) hp)) :
    Atlas500.GroupC.TCS2861 := by
  obtain ⟨A,B,hAB⟩ := word_advance F k a b
  apply reduce_to_three (seqBlock joinRows F) (beginRare T) (tryRare T) k A B (max K 630+2)
  intro n hn I p hm hp
  let ho := independence_ok I
  let r := orderOf (independence I) p
  let τ := ref I p r
  let hr := order_maximal hn hm ho hp
  let c := condition hm ho τ
  let e := enumeration I p r
  have hc := conditioned hn hm ho hp hr τ
  let G := explicitRule hm ho hp τ c hc.1 e
  have hw := room hk G.work_le
  obtain ⟨hf,xs,hu,hall,hh⟩ := h n hn I p hm hp
  obtain ⟨s,d,hs,hd,h₁,h₂⟩ := run_trial hh (trial_size τ c hm hp hr hc.1 hc.2.1 xs hu hall)
  exact ⟨⟨hw,hAB _ (hf hw)⟩,xs,hu,hall,encode p,false,s,d,hs,hd,h₁,h₂⟩
end
end BasisSampling.Program.Minimize

-- FamilyBounds
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Short (L f : ι → ℕ) := ∃ a b : ℕ, ∀ i, f i ≤ a*(L i+1)^b

namespace Short

lemma const (L : ι → ℕ) (c : ℕ) : Short L (fun _ => c) :=
  ⟨c,0,by simp⟩
lemma arg (L : ι → ℕ) : Short L L :=
  ⟨1,1,by simp⟩
lemma reindex (h : Short L f) (e : κ → ι) :
    Short (fun i => L (e i)) (fun i => f (e i)) := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b,fun i => t (e i)⟩
lemma below (h : Short L f) (hg : ∀ i, g i ≤ f i) : Short L g := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b,fun i => (hg i).trans (t i)⟩
lemma add (h : Short L f) (k : Short L g) : Short L (fun i => f i + g i) := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨c,d,u⟩ := k
  refine ⟨a+c,b+d,fun i => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((t i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((u i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
lemma mul (h : Short L f) (k : Short L g) : Short L (fun i => f i * g i) := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨c,d,u⟩ := k
  refine ⟨a*c,b+d,fun i => (Nat.mul_le_mul (t i) (u i)).trans ?_⟩
  rw [pow_add]
  exact le_of_eq (by ring)
lemma pow (h : Short L f) (b : ℕ) : Short L (fun i => f i ^ b) := by
  obtain ⟨a,d,t⟩ := h
  refine ⟨a^b,d*b,fun i => ?_⟩
  rw [pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (t i) _
lemma trans (h : Short f g) (k : Short L f) : Short L g := by
  obtain ⟨a,b,t⟩ := h
  exact ((const L a).mul ((k.add (.const L 1)).pow b)).below t
lemma clock (h : Short L f) : ∃ a b, ∀ i, f i ≤ poly a b (L i) := by
  obtain ⟨a,b,t⟩ := h
  refine ⟨a,b,fun i => (t i).trans ?_⟩
  unfold poly
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

lemma rare (h : Short (fun i => 2^((L i+2)^2)) f) :
    ∃ k, ∀ i, Polar.Scale (L i+2) k (f i) := by
  obtain ⟨a,b,t⟩ := h
  refine ⟨a+(1+1)*b,fun i => ?_⟩
  have hh : 1 ≤ L i+2 := by omega
  have hp : Polar.Scale (L i+2) 1 (2^((L i+2)^2)) := Polar.Scale.expo (by simp)
  exact ((Polar.Scale.small hh a).mul ((hp.add hh Polar.Scale.one).pow b)).weaken (t i)

end Short
end
end BasisSampling.Program.Tape

-- WordMachine
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def work (u v : Bits) (b : Bool) := four [] u [] v [] b

def Sized (L : ι → ℕ) (x : ι → Bits) := Short L (fun i => (x i).length)

def Computes (O : ι → Oracle) (L : ι → ℕ) (x y : ι → Bits) :=
  Sized L y ∧
  ∃ (Q : Type) (_ : Fintype Q) (T : Block 3 Q) (cost : ι → ℕ),
    Short L cost ∧ ∀ (i : ι) (v : Bits) (b : Bool), ∃ (w : Bool) (t : ℕ),
      t ≤ cost i ∧ Exec T (O i) (work (x i) v b) (work (y i) v w) t

namespace Computes

lemma size (h : Computes O L x y) : Sized L y := h.1

lemma reindex (h : Computes O L x y) (e : κ → ι) :
    Computes (fun i => O (e i)) (fun i => L (e i)) (fun i => x (e i))
      (fun i => y (e i)) := by
  obtain ⟨hy,Q,hQ,T,f,hf,hT⟩ := h
  exact ⟨Short.reindex hy e,Q,hQ,T,fun i => f (e i),hf.reindex e,fun i => hT (e i)⟩

lemma enlarge (h : Computes O f x y) (hf : Short L f) : Computes O L x y := by
  obtain ⟨hy,Q,hQ,T,u,hu,hT⟩ := h
  exact ⟨Short.trans hy hf,Q,hQ,T,u,hu.trans hf,hT⟩

lemma refl (O : ι → Oracle) (hx : Sized L x) : Computes O L x x := by
  let op : Atomic 3 := fun _ _ _ => (idle 3,.wait)
  refine ⟨hx,Unit,inferInstance,atom op,fun _ => 1,.const L 1,
    fun i v b => ⟨b,1,le_rfl,?_⟩⟩
  apply exec_atom
  intro r
  exact store_eq (fun _ => rfl) rfl rfl rfl

lemma seq (h : Computes O L x y) (k : Computes O L y z) : Computes O L x z := by
  obtain ⟨_,Q,hQ,T,u,hu,hT⟩ := h
  obtain ⟨hz,R,hR,U,v,hv,hU⟩ := k
  refine ⟨hz,_,inferInstance,seqBlock T U,_,hu.add hv,?_⟩
  intro i w b
  obtain ⟨c,t,ht,he⟩ := hT i w b
  obtain ⟨d,s,hs,hf⟩ := hU i w c
  exact ⟨d,t+s,Nat.add_le_add ht hs,he.then_do hf⟩

lemma congr (h : Computes O L x y) (he : ∀ i, y i = z i) : Computes O L x z :=
  (funext he : y = z) ▸ h

end Computes
end
end BasisSampling.Program.Tape

-- FrameWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def frame : Bits → Bits → Bits
  | [],v => false :: v
  | b::u,v => true :: b :: frame u v

lemma frame_length (u v : Bits) : (frame u v).length = 2*u.length+1+v.length := by
  induction u with
  | nil => simp [frame,Nat.add_comm]
  | cons i u ih =>
    simp only [frame,List.length_cons,ih]
    omega

def moveOut : Atomic 3 := fun x _ _ =>
  (![.push ((x 1).getD false),.pop,.keep,.keep],.wait)
def moveIn : Atomic 3 := fun x _ _ =>
  (![.pop,.push ((x 0).getD false),.keep,.keep],.wait)

variable (D : Oracle) (b : Bool)

lemma move_out (i : Bool) (u y w v : Bits) :
    Exec (atom moveOut) D (four u (i::y) w v [] b) (four (i::u) y w v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma move_in (i : Bool) (u y w v : Bits) :
    Exec (atom moveIn) D (four (i::u) y w v [] b) (four u (i::y) w v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma out_iter (u y w v : Bits) :
    Iter (nonempty 1) (atom moveOut) D (four u y w v [] b)
      (four (y.reverse++u) [] w v [] b) (2*y.length+1) := by
  induction y generalizing u with
  | nil => exact .stop (fun _ => rfl)
  | cons i y ih =>
    have h := Iter.step (g:=nonempty 1) (fun _ => rfl) (move_out D b i u y w v) (ih (i::u))
    simpa [show 1+(2*y.length+1)+1 = 2*(y.length+1)+1 by omega] using h

lemma in_iter (u y w v : Bits) :
    Iter (nonempty 0) (atom moveIn) D (four u y w v [] b)
      (four [] (u.reverse++y) w v [] b) (2*u.length+1) := by
  induction u generalizing y with
  | nil => exact .stop (fun _ => rfl)
  | cons i u ih =>
    have h := Iter.step (g:=nonempty 0) (fun _ => rfl) (move_in D b i u y w v) (ih (i::y))
    simpa [show 1+(2*u.length+1)+1 = 2*(u.length+1)+1 by omega] using h
end
end BasisSampling.Program.Tape

-- PushFrame
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def terminator : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.push false],.wait)
def marker : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.push true],.wait)
def capture (copy : Bool) : Atomic 3 := fun v _ _ =>
  let p := Edit.push ((v (if copy then 0 else 1)).getD false)
  (if copy then ![.pop,p,.keep,p] else ![.keep,.pop,.keep,p],.wait)

def remaining (copy : Bool) := nonempty (if copy then 0 else 1)
def captureBit (copy : Bool) := seqBlock (atom (capture copy)) (atom marker)
def stash (copy : Bool) :=
  seqBlock (atom terminator) (loop (remaining copy) (captureBit copy))

def st (copy : Bool) (x y v : Bits) (b : Bool) :=
  if copy then four x y [] v [] b else four y x [] v [] b
def echoed (copy : Bool) (x : Bits) := if copy then x else []

variable (D : Oracle) (b c : Bool)

lemma begin_stash (u y v : Bits) :
    Exec (atom terminator) D (st c u y v b) (st c u y (false::v) b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
  intro j; fin_cases j <;> cases c <;> rfl

lemma capture_one (u y v : Bits) (i : Bool) :
    Exec (captureBit c) D (st c (i::u) y v b)
      (st c u (echoed c [i] ++ y) (true::i::v) b) 2 := by
  refine Exec.then_do (t:=1) (u:=1) (b:=st c u (echoed c [i] ++ y) (i::v) b) ?_ ?_
  all_goals
    apply exec_atom
    intro r
    refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
    intro j; fin_cases j <;> cases c <;> rfl

lemma capture_iter (x y u v : Bits) :
    Iter (remaining c) (captureBit c) D (st c x y (frame u v) b)
      (st c [] (echoed c x.reverse ++ y) (frame (x.reverse++u) v) b)
      (3*x.length+1) := by
  induction x generalizing y u with
  | nil =>
    simp only [List.reverse_nil,show echoed c [] = [] by cases c <;> rfl,List.nil_append]
    exact .stop (fun _ => by cases c <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g:=remaining c) (fun _ => by cases c <;> rfl)
      (capture_one D b c x y (frame u v) i) (ih (echoed c [i] ++ y) (i::u))
    have he : echoed c (x.reverse ++ [i]) ++ y =
        echoed c x.reverse ++ (echoed c [i] ++ y) := by cases c <;> simp [echoed]
    rw [List.reverse_cons,he,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 2+(3*x.length+1)+1 by omega]
    exact h

theorem stash_exec (x y v : Bits) :
    Exec (stash c) D (st c x y v b)
      (st c [] (echoed c x.reverse ++ y) (frame x.reverse v) b) (3*x.length+2) := by
  have h := (begin_stash D b c x y v).then_do (capture_iter D b c x y [] v).exec
  simpa only [stash,frame,List.append_nil,show 1+(3*x.length+1) = 3*x.length+2 by omega] using h
end
end BasisSampling.Program.Tape

-- PopFrame
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def topFlag : Guard 3 := fun x _ _ => (x 3).getD false
def takeFlag : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.pop],.wait)
def takeBit (packed : Bool) : Atomic 3 := fun x _ _ =>
  let t := Edit.push ((x 3).getD false)
  (if packed then ![.keep,t,.keep,.pop] else ![t,.keep,.keep,.pop],.wait)
def lead (packed : Bool) : Atomic 3 := fun _ _ _ =>
  (![.keep,if packed then .push true else .keep,.keep,.keep],.wait)
def takePair (packed : Bool) :=
  seqBlock (atom takeFlag) (seqBlock (atom (takeBit packed)) (atom (lead packed)))
def unstash (packed : Bool) := seqBlock (loop topFlag (takePair packed)) (atom takeFlag)

def dest (packed : Bool) (x y v : Bits) (b : Bool) : Store 3 :=
  if packed then four [] (frame x y) [] v [] b else four x y [] v [] b

variable (D : Oracle) (b c : Bool)

lemma flag_exec (x y v : Bits) (i : Bool) :
    Exec (atom takeFlag) D (dest c x y (i::v) b) (dest c x y v b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
  intro j; fin_cases j <;> cases c <;> rfl

lemma take_pair (x y v : Bits) (i : Bool) :
    Exec (takePair c) D (dest c x y (true::i::v) b)
      (dest c (i::x) y v b) 3 := by
  let a := if c then four [] (i::frame x y) [] v [] b else four (i::x) y [] v [] b
  refine (flag_exec D b c x y (i::v) true).then_do
    (Exec.then_do (b:=a) (t:=1) (u:=1) ?_ ?_)
  all_goals
    apply exec_atom
    intro r
    refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
    intro j; fin_cases j <;> cases c <;> rfl

lemma pop_iter (x y u v : Bits) :
    Iter topFlag (takePair c) D (dest c u y (frame x v) b)
      (dest c (x.reverse++u) y (false::v) b) (4*x.length+1) := by
  induction x generalizing u with
  | nil => exact .stop (fun _ => by cases c <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g:=topFlag) (fun _ => by cases c <;> rfl)
      (take_pair D b c u y (frame x v) i) (ih (i::u))
    simpa [frame,show 3+(4*x.length+1)+1 = 4*(x.length+1)+1 by omega] using h

theorem unstash_exec (x y v : Bits) :
    Exec (unstash c) D (dest c [] y (frame x v) b)
      (dest c x.reverse y v b) (4*x.length+2) := by
  have h := (pop_iter D b c x y [] v).exec
  rw [List.append_nil] at h
  exact h.then_do (flag_exec D b c _ _ _ false)
end
end BasisSampling.Program.Tape

-- SaveInput
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def save := seqBlock (loop (nonempty 1) (atom moveOut)) (stash true)
def swap := seqBlock (unstash false)
  (seqBlock (stash false) (loop (nonempty 0) (atom moveIn)))
def assemble := seqBlock (atom (Stream.tag false)) (unstash true)

variable (D : Oracle) (b : Bool)

lemma save_exec (x v : Bits) :
    Exec save D (work x v b) (work x (frame x v) b) (5*x.length+3) := by
  have hh := (out_iter D b [] x [] v).exec
  rw [List.append_nil] at hh
  have h := stash_exec D b true x.reverse [] v
  simp only [echoed,if_true,List.reverse_reverse,List.append_nil,List.length_reverse] at h
  rw [show 5*x.length+3 = (2*x.length+1)+(3*x.length+2) by omega]
  exact hh.then_do h

lemma swap_exec (x y v : Bits) :
    Exec swap D (work y (frame x v) b) (work x (frame y.reverse v) b)
      (6*x.length+3*y.length+5) := by
  have hh := unstash_exec D b false x y v
  have hs := stash_exec D b false y x.reverse v
  have h := (in_iter D b x.reverse [] [] (frame y.reverse v)).exec
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  rw [show 6*x.length+3*y.length+5 = (4*x.length+2)+((3*y.length+2)+(2*x.length+1)) by omega]
  exact hh.then_do (hs.then_do h)

lemma prefix_exec (x v : Bits) (i : Bool) :
    Exec (atom (Stream.tag i)) D (work x v b) (work (i::x) v b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma assemble_exec (x y v : Bits) :
    Exec assemble D (work y (frame x.reverse v) b) (work (frame x y) v b)
      (4*x.length+3) := by
  have h := unstash_exec D b true x.reverse y v
  rw [List.reverse_reverse,List.length_reverse] at h
  rw [show 4*x.length+3 = 1+(4*x.length+2) by omega]
  exact (prefix_exec D b y _ false).then_do h
end
end BasisSampling.Program.Tape

-- PairWords
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma sized_frame (hx : Sized L x) (hy : Sized L y) :
    Sized L (fun i => frame (x i) (y i)) := by
  unfold Sized at *
  simp only [frame_length]
  exact ((((Short.const L 2).mul hx).add (.const L 1)).add hy)

theorem Computes.pair (h : Computes O L x y) (k : Computes O L x z)
    (hx : Sized L x) : Computes O L x (fun i => frame (y i) (z i)) := by
  obtain ⟨hy,Q,hQ,T,u,hu,hT⟩ := h
  obtain ⟨hz,R,hR,U,v,hv,hU⟩ := k
  have ha := ((Short.const L 5).mul hx).add (.const L 3)
  have hc := (((Short.const L 6).mul hx).add ((Short.const L 3).mul hy)).add (.const L 5)
  have hd := ((Short.const L 4).mul hy).add (.const L 3)
  refine ⟨sized_frame hy hz,_,inferInstance,
    seqBlock save (seqBlock T (seqBlock swap (seqBlock U assemble))),
    _,ha.add (hu.add (hc.add (hv.add hd))),?_⟩
  intro i w b
  obtain ⟨c,t,ht,he⟩ := hT i (frame (x i) w) b
  obtain ⟨d,s,hs,hf⟩ := hU i (frame (y i).reverse w) c
  have e := (save_exec (O i) b (x i) w).then_do
    (he.then_do ((swap_exec (O i) c (x i) (y i) w).then_do
      (hf.then_do (assemble_exec (O i) d (y i) (z i) w))))
  exact ⟨d,_,Nat.add_le_add le_rfl (Nat.add_le_add ht
    (Nat.add_le_add le_rfl (Nat.add_le_add hs le_rfl))),e⟩
end
end BasisSampling.Program.Tape

-- PeelWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def haveBit : Guard 3 := fun x _ _ => (x 1).getD false
def dropBit : Atomic 3 := fun _ _ _ => (![.keep,.pop,.keep,.keep],.wait)
def readBit (c : Bool) : Atomic 3 :=
  fun x _ _ => (![if c then .push ((x 1).getD false) else .keep,.pop,.keep,.keep],.wait)
def readOne (c : Bool) := seqBlock (atom dropBit) (atom (readBit c))
def peel (c : Bool) := seqBlock (loop haveBit (readOne c)) (atom dropBit)
def clear := loop (nonempty 1) (atom dropBit)

variable (D : Oracle) (b c : Bool)

lemma drop_exec (u x w v : Bits) (i : Bool) :
    Exec (atom dropBit) D (four u (i::x) w v [] b) (four u x w v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma read_bit (u x v : Bits) (i : Bool) :
    Exec (atom (readBit c)) D (four u (i::x) [] v [] b) (four (echoed c [i] ++ u) x [] v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> cases c <;> rfl

lemma peel_iter (u x y v : Bits) :
    Iter haveBit (readOne c) D (four u (frame x y) [] v [] b)
      (four (echoed c x.reverse ++ u) (false::y) [] v [] b) (3*x.length+1) := by
  induction x generalizing u with
  | nil =>
    rw [List.reverse_nil,show echoed c [] = [] by cases c <;> rfl,List.nil_append]
    exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g:=haveBit) (P:=readOne c) (fun _ => rfl)
      ((drop_exec D b u (i::frame x y) [] v true).then_do (read_bit D b c u _ v i))
      (ih (echoed c [i]++u))
    have he : echoed c (x.reverse ++ [i]) ++ u =
        echoed c x.reverse ++ (echoed c [i] ++ u) := by cases c <;> simp [echoed]
    rw [List.reverse_cons,he,List.length_cons,show 3*(x.length+1)+1 = 2+(3*x.length+1)+1 by omega]
    exact h

lemma peel_exec (x y v : Bits) :
    Exec (peel c) D (work (frame x y) v b) (four (echoed c x.reverse) y [] v [] b)
      (3*x.length+2) := by
  have h := (peel_iter D b c [] x y v).exec
  rw [List.append_nil] at h
  exact h.then_do (drop_exec D b _ y [] v false)

lemma clear_iter (u x w v : Bits) :
    Iter (nonempty 1) (atom dropBit) D (four u x w v [] b)
      (four u [] w v [] b) (2*x.length+1) := by
  induction x with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g:=nonempty 1) (fun _ => rfl) (drop_exec D b u x w v i) ih
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h
end
end BasisSampling.Program.Tape

-- ProjectWords
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def leftSide := seqBlock (peel true) (seqBlock clear (loop (nonempty 0) (atom moveIn)))

lemma left_exec (D : Oracle) (b : Bool) (x y v : Bits) :
    Exec leftSide D (work (frame x y) v b) (work x v b)
      (5*x.length+2*y.length+4) := by
  have hh := (clear_iter D b x.reverse y [] v).exec
  have hp := (in_iter D b x.reverse [] [] v).exec
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hp
  rw [show 5*x.length+2*y.length+4 = (3*x.length+2)+((2*y.length+1)+(2*x.length+1)) by omega]
  exact (peel_exec D b true x y v).then_do (hh.then_do hp)

lemma halves (h : Sized L (fun i => frame (x i) (y i))) :
    Sized L x ∧ Sized L y := by
  constructor
  · exact Short.below h (fun i => by rw [frame_length]; omega)
  · exact Short.below h (fun i => by rw [frame_length]; omega)

lemma Computes.left (h : Computes O L x (fun i => frame (y i) (z i))) :
    Computes O L x y := by
  obtain ⟨hy,hz⟩ := halves h.size
  have ht := (((Short.const L 5).mul hy).add ((Short.const L 2).mul hz)).add (.const L 4)
  exact h.seq ⟨hy,_,inferInstance,leftSide,_,ht,
    fun i v b => ⟨b,_,le_rfl,left_exec (O i) b (y i) (z i) v⟩⟩

lemma Computes.right (h : Computes O L x (fun i => frame (y i) (z i))) :
    Computes O L x z := by
  obtain ⟨hy,hz⟩ := halves h.size
  have ht := ((Short.const L 3).mul hy).add (.const L 2)
  exact h.seq ⟨hz,_,inferInstance,peel false,_,ht,
    fun i v b => ⟨b,_,le_rfl,peel_exec (O i) b false (y i) (z i) v⟩⟩
end
end BasisSampling.Program.Tape

-- BitOps
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Computes.cons (h : Computes O L x y) (i : Bool) :
    Computes O L x (fun j => i::y j) := by
  apply h.seq
  refine ⟨Short.add h.size (.const L 1),_,inferInstance,
    atom (Stream.tag i),_,Short.const L 1,?_⟩
  exact fun j v b => ⟨b,1,le_rfl,prefix_exec (O j) b _ v i⟩

lemma Computes.prepend (h : Computes O L x y) (u : Bits) :
    Computes O L x (fun j => u ++ y j) := by
  induction u with
  | nil => exact h
  | cons i u ih => exact ih.cons i

lemma Computes.constant (O : ι → Oracle) (hx : Sized L x) (u : Bits) :
    Computes O L x (fun _ => u) := by
  have he : Computes O L x (fun _ => []) := by
    refine ⟨Short.const L 0,_,inferInstance,clear,_,((Short.const L 2).mul hx).add (.const L 1),?_⟩
    exact fun i v b => ⟨b,_,le_rfl,(clear_iter (O i) b [] (x i) [] v).exec⟩
  exact (he.prepend u).congr (fun _ => List.append_nil _)

lemma safe_pop (D : Oracle) (b : Bool) (x v : Bits) :
    Exec (atom dropBit) D (work x v b) (work x.tail v b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma Computes.tail (h : Computes O L x y) :
    Computes O L x (fun i => (y i).tail) := by
  apply h.seq
  have hs : Sized L (fun i => (y i).tail) :=
    Short.below h.size (fun i => by simp)
  exact ⟨hs,_,inferInstance,atom dropBit,_,Short.const L 1,
    fun i v b => ⟨b,_,le_rfl,safe_pop (O i) b (y i) v⟩⟩

lemma Computes.uncons {p : ι → Bool} (h : Computes O L x (fun i => p i::y i)) :
    Computes O L x y := h.tail

lemma Computes.suffix (h : Computes O L x y) (k : ℕ) :
    Computes O L x (fun i => (y i).drop k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact ih.tail.congr (fun i => by simp [List.tail_drop])
end
end BasisSampling.Program.Tape

-- ConditionalWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma choose_bound {p : ι → Bool}
    (ht : Short (fun i : {i // p i = true} => L i) (fun i => f i))
    (hf : Short (fun i : {i // p i = false} => L i) (fun i => f i)) :
    Short L f := by
  obtain ⟨a,b,t⟩ := ht.clock
  obtain ⟨c,d,u⟩ := hf.clock
  refine ⟨a+c+1,b+d+1,fun i => ?_⟩
  change _ ≤ poly (a+c) (b+d) (L i)
  cases h : p i with
  | false => exact (u ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl)
  | true => exact (t ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl)

def Restricted (O : ι → Oracle) (L : ι → ℕ) (x y : ι → Bits) (p : ι → Prop) :=
  Computes (fun i : { i // p i } => O i) (fun i => L i) (fun i => x i) (fun i => y i)

lemma dispatch {p : ι → Bool}
    (ht : Restricted O L x y (fun i => p i = true))
    (hf : Restricted O L x y (fun i => p i = false)) :
    Computes O L (fun i => p i::x i) y := by
  obtain ⟨hy,Q,hQ,T,u,hu,hT⟩ := ht
  obtain ⟨hz,R,hR,U,v,hv,hU⟩ := hf
  obtain ⟨a,b,ha⟩ := hu.clock
  obtain ⟨c,d,hc⟩ := hv.clock
  have bound : Short L (fun i => poly (a+c) (b+d) (L i)) :=
    ⟨a+c+1,b+d+1,fun _ => le_rfl⟩
  refine ⟨choose_bound (p:=p) hy hz,_,inferInstance,
    branch haveBit (seqBlock (atom dropBit) T) (seqBlock (atom dropBit) U),_,
    ((Short.const L 1).add bound).add (.const L 1),?_⟩
  intro i w r
  dsimp only
  cases h : p i with
  | true =>
    obtain ⟨s,t,hle,e⟩ := hT ⟨i,h⟩ w r
    have hu' : t ≤ poly (a+c) (b+d) (L i) :=
      hle.trans ((ha ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl))
    exact ⟨s,_,Nat.add_le_add (Nat.add_le_add le_rfl hu') le_rfl,
      exec_branch_left (fun _ => rfl) ((drop_exec (O i) r [] (x i) [] w true).then_do e)⟩
  | false =>
    obtain ⟨s,t,hle,e⟩ := hU ⟨i,h⟩ w r
    have hu' : t ≤ poly (a+c) (b+d) (L i) :=
      hle.trans ((hc ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl))
    exact ⟨s,_,Nat.add_le_add (Nat.add_le_add le_rfl hu') le_rfl,
      exec_branch_right (fun _ => rfl) ((drop_exec (O i) r [] (x i) [] w false).then_do e)⟩

theorem Computes.casesOnBit {p : ι → Bool} (h : Computes O L x (fun i => [p i]))
    (hx : Sized L x) (ht : Restricted O L x y (fun i => p i = true))
    (hf : Restricted O L x y (fun i => p i = false)) : Computes O L x y := by
  have hc : Computes O L x (fun i => p i::false::x i) := (h.pair (Computes.refl O hx) hx).tail
  apply hc.seq
  apply dispatch (p:=p)
  · have hs : Sized (fun i : {i // p i = true} => L i) (fun i => false::x i) :=
      (Short.reindex hx Subtype.val).add (.const _ 1)
    exact (Computes.refl (fun i : {i // p i = true} => O i) hs).tail.seq ht
  · have hs : Sized (fun i : {i // p i = false} => L i) (fun i => false::x i) :=
      (Short.reindex hx Subtype.val).add (.const _ 1)
    exact (Computes.refl (fun i : {i // p i = false} => O i) hs).tail.seq hf
end
end BasisSampling.Program.Tape

-- TraceLoop
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def flagged (n j : ℕ) (u : Bits) : Bits := decide (j<n) :: u

lemma trace_loop {Q : Type} (P : Block 3 Q) (D : Oracle) (v : Bits)
    (n a : ℕ) (states : ℕ → Bits)
    (step : ∀ j, j < n → ∀ b : Bool, ∃ (c : Bool) (t : ℕ), t ≤ a ∧
        Exec P D (work (flagged n j (states j)) v b)
          (work (flagged n (j+1) (states (j+1))) v c) t)
    (l j : ℕ) (e : j+l=n) (b : Bool) :
    ∃ (c : Bool) (t : ℕ), t ≤ (a+1)*l+1 ∧
      Iter haveBit P D (work (flagged n j (states j)) v b)
        (work (flagged n n (states n)) v c) t := by
  induction l generalizing j b with
  | zero =>
    have hj : j = n := by omega
    subst j
    refine ⟨b,1,by omega,.stop ?_⟩
    intro w
    change decide (n<n) = false
    simp
  | succ l ih =>
    have hj : j < n := by omega
    obtain ⟨c,t,ht,hp⟩ := step j hj b
    obtain ⟨d,u,hu,hq⟩ := ih (j+1) (by omega) c
    refine ⟨d,t+u+1,?_,.step ?_ hp hq⟩
    · rw [Nat.mul_succ]
      omega
    · intro w
      exact decide_eq_true hj

abbrev Stages (N : ι → ℕ) := (i : ι) × Fin (N i)
def trace (N : ι → ℕ) (s : ι → ℕ → Bits) (i : ι) (j : ℕ) :=
  flagged (N i) j (s i j)

theorem Computes.iterate {N : ι → ℕ} (s : ι → ℕ → Bits) (hn : Short L N)
    (start : Computes O L x (fun i => trace N s i 0))
    (done : Sized L (fun i => s i (N i)))
    (step : Computes (fun j : Stages N => O j.1) (fun j => L j.1)
      (fun j => trace N s j.1 j.2.val) (fun j => trace N s j.1 (j.2.val+1))) :
    Computes O L x (fun i => s i (N i)) := by
  obtain ⟨_,Q,hQ,P,u,hu,hP⟩ := step
  obtain ⟨a,b,ha⟩ := hu.clock
  have hp : Short L (fun i => poly a b (L i)) := ⟨a+1,b+1,fun _ => le_rfl⟩
  have cost := ((hp.add (.const L 1)).mul hn).add (.const L 1)
  have hc : Computes O L (fun i => trace N s i 0) (fun i => trace N s i (N i)) := by
    refine ⟨Short.add done (.const L 1),_,inferInstance,loop haveBit P,_,cost,?_⟩
    intro i v d
    have one : ∀ j, j < N i → ∀ b' : Bool, ∃ (c : Bool) (t : ℕ), t ≤ poly a b (L i) ∧
        Exec P (O i) (work (trace N s i j) v b') (work (trace N s i (j+1)) v c) t := by
      intro j hj b'
      let z : Stages N := ⟨i,⟨j,hj⟩⟩
      obtain ⟨c,t,ht,he⟩ := hP z v b'
      exact ⟨c,t,ht.trans (ha z),he⟩
    obtain ⟨c,t,ht,he⟩ := trace_loop P (O i) v (N i) (poly a b (L i)) (s i) one
      (N i) 0 (Nat.zero_add _) d
    exact ⟨c,t,ht,he.exec⟩
  exact (start.seq hc).tail
end
end BasisSampling.Program.Tape

-- OutputWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def report (again : Bool) (x y : Bits) : Bits := again :: frame x.reverse y
def result (again : Bool) (x y : Bits) : Store 3 :=
  four x y [] (if again then [true] else []) [] false
def reset : Atomic 3 := fun _ _ _ => (idle 3,.submit)
def more (b : Bool) : Atomic 3 := fun _ _ _ =>
  (![.keep,.keep,.keep,if b then .push true else .keep],.wait)
def finish := seqBlock (atom reset)
  (branch haveBit
    (seqBlock (atom dropBit) (seqBlock (peel true) (atom (more true))))
    (seqBlock (atom dropBit) (seqBlock (peel true) (atom (more false)))))

variable {n : ℕ} {I : Subsets n → Prop}

lemma no_empty (hn : 0 < n) (I : Subsets n → Prop) : ask I [] = false := by
  rw [ask,decide_eq_false_iff_not]
  rintro ⟨S,hS,_⟩
  have he := congrArg List.length hS
  simp at he
  omega

lemma reset_exec (hn : 0 < n) (I : Subsets n → Prop) (b : Bool) (x : Bits) :
    Exec (atom reset) (ask I) (work x [] b) (work x [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl ?_ rfl
  · intro j
    rfl
  · exact no_empty hn I

lemma finish_more (D : Oracle) (b : Bool) (x y : Bits) :
    Exec (atom (more b)) D (four x y [] [] [] false) (result b x y) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> cases b <;> rfl

theorem finish_exec (hn : 0 < n) (I : Subsets n → Prop) (c b : Bool) (x y : Bits) :
    Exec finish (ask I) (work (report c x y) [] b) (result c x y)
      (3*x.length+6) := by
  have hp := peel_exec (ask I) false true x.reverse y []
  rw [List.reverse_reverse,List.length_reverse] at hp
  have hc := (drop_exec (ask I) false [] (frame x.reverse y) [] [] c).then_do
    (hp.then_do (finish_more (ask I) c x y))
  rw [show 3*x.length+6 = 1+((1+((3*x.length+2)+1))+1) by omega]
  apply (reset_exec hn I b (report c x y)).then_do
  cases c with
  | false => exact exec_branch_right (fun _ => rfl) hc
  | true => exact exec_branch_left (fun _ => rfl) hc
end
end BasisSampling.Program.Tape

-- AnswerWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw

structure Answer where
  again : Bool
  left : Bits
  right : Bits

def Answer.bits (a : Answer) := report a.again a.left a.right
def Answer.store (a : Answer) := result a.again a.left a.right

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def answer (u : Bits) (m : ℕ) : Option (Admissible I p r) → Answer
  | none => ⟨true,marks m,u⟩
  | some i => ⟨false,masks i.val 0 n,setBits (∅ : Subsets n)⟩

lemma answer_ok (u : Bits) (m : ℕ) (i : Option (Admissible I p r)) :
    Stream.Returns u m (answer u m i).store i := by
  cases i with
  | none => rfl
  | some i => exact ⟨false,rfl⟩

lemma Answer.bound (a : Answer) : a.left.length ≤ a.bits.length := by
  simp only [bits,report,List.length_cons,frame_length,List.length_reverse]
  omega

theorem extract {n : ι → ℕ} {I : ∀ i, Subsets (n i) → Prop} (hn : ∀ i, 0 < n i)
    {A : ι → Answer} (h : Computes (fun i => ask (I i)) L x (fun i => (A i).bits)) :
    ∃ (Q : Type) (_ : Fintype Q) (P : Block 3 Q) (u : ι → ℕ),
      Short L u ∧ ∀ i, ∃ t, t ≤ u i ∧
        Exec P (ask (I i)) (buffer (x i) false []) (A i).store t := by
  obtain ⟨hy,Q,hQ,T,f,hf,hT⟩ := h
  have ha := Short.below hy (g:=fun i => (A i).left.length) (fun i => (A i).bound)
  refine ⟨_,inferInstance,seqBlock T finish,_,
    hf.add (((Short.const L 3).mul ha).add (.const L 6)),?_⟩
  intro i
  obtain ⟨b,t,ht,he⟩ := hT i [] false
  exact ⟨_,Nat.add_le_add ht le_rfl,he.then_do
    (finish_exec (hn i) (I i) (A i).again b (A i).left (A i).right)⟩
end
end BasisSampling.Program.Tape

-- EnumerateOrders
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {U : Subsets n → Bool}

def number (i : Admissible I p r) : Fin (n^n) :=
  finFunctionFinEquiv i.val

def tryOrder (hm : matroid I) (ho : Agrees U I) (p : Fin n → ℚ) (r : Order n)
    (j : Fin (n^n)) : Option (Admissible I p r) :=
  let f := finFunctionFinEquiv.symm j
  if hb : Function.Bijective f then
    let a := Equiv.ofBijective f hb
    if he : ∀ k ∈ cutsZ U p r, pre a k = pre r k then
      some ⟨a,by unfold compatible; rwa [←cuts_eq hm ho]⟩
    else none
  else none

lemma recover_order (hm : matroid I) (ho : Agrees U I) (i : Admissible I p r) :
    tryOrder hm ho p r (number i) = some i := by
  unfold tryOrder number
  simp only [Equiv.symm_apply_apply,dif_pos i.val.bijective]
  have h : ∀ k ∈ cutsZ U p r, pre i.val k = pre r k := by
    rw [cuts_eq hm ho]
    exact i.property
  split
  · congr 1
    apply Subtype.ext
    ext j
    rfl
  · rename_i hn
    exact (hn h).elim

lemma order_number (hm : matroid I) (ho : Agrees U I)
    {j : Fin (n^n)} {i : Admissible I p r}
    (h : tryOrder hm ho p r j = some i) : number i = j := by
  unfold tryOrder at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact finFunctionFinEquiv.apply_symm_apply j
    · contradiction
  · contradiction

def orders (hm : matroid I) (ho : Agrees U I) (p : Fin n → ℚ) (r : Order n) :=
  (List.finRange (n^n)).filterMap (tryOrder hm ho p r)

lemma all_orders (hm : matroid I) (ho : Agrees U I) (i : Admissible I p r) :
    i ∈ orders hm ho p r :=
  List.mem_filterMap.mpr ⟨number i,List.mem_finRange _,recover_order hm ho i⟩

lemma unique_orders (hm : matroid I) (ho : Agrees U I) (p : Fin n → ℚ) (r : Order n) :
    (orders hm ho p r).Nodup := by
  unfold orders
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro j l i h k
  exact (order_number hm ho h).symm.trans (order_number hm ho k)
end
end BasisSampling.Program.Tape

-- SamplerInputs
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

structure Instance where
  n : ℕ
  hn : 0 < n
  I : Subsets n → Prop
  p : Fin n → ℚ
  hm : matroid I
  hp : Promised I p

namespace Instance

variable (s : Instance)

def input := encode s.p
def oracle := ask s.I
def order := orderOf (independence s.I) s.p
lemma chain : MaxChain s.I s.p s.order :=
  order_maximal s.hn s.hm (independence_ok s.I) s.hp

def base := ref s.I s.p s.order
def basisFrame := condition s.hm (independence_ok s.I) s.base

lemma good : (Polar.frame s.base s.basisFrame).det ≠ 0 ∧ Stable s.base (Polar.frame s.base s.basisFrame) :=
  let h := conditioned s.hn s.hm (independence_ok s.I) s.hp s.chain s.base
  ⟨h.1,h.2.1⟩

def transition := counted s.hm s.hp s.chain s.base s.basisFrame s.good.1 s.good.2
def listing := orders s.hm (independence_ok s.I) s.p s.order
lemma unique : s.listing.Nodup := unique_orders s.hm (independence_ok s.I) s.p s.order
lemma full : ∀ i, i ∈ s.listing := all_orders s.hm (independence_ok s.I)

def repairTable := s.transition.table s.hm s.hp s.chain (precise s.input)
  s.listing s.unique s.full

lemma repair_width : Scale (s.input.length+2) 624 s.repairTable.bits :=
  trial_size s.base s.basisFrame s.hm s.hp s.chain s.good.1 s.good.2 s.listing s.unique s.full

def dim := dimension s.I s.p s.order
def layout := enumeration s.I s.p s.order

lemma slots {k : ℕ} (hk : Stream.Holds k) :
    widthOf s.p s.dim ≤ Stream.capacity k s.input.length :=
  Stream.room hk (explicitRule s.hm (independence_ok s.I) s.hp s.base
    s.basisFrame s.good.1 s.layout).work_le

def path {k : ℕ} (hk : Stream.Holds k) :=
  runPath s.hm (independence_ok s.I) s.base s.basisFrame s.layout (s.slots hk)
end Instance
end
end BasisSampling.Program.Tape

-- OrdinaryInput
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan

structure Ordinary (k : ℕ) where
  s : Instance
  l : ℕ
  digits : Prefix (Stream.capacity k s.input.length) (l+1)

namespace Ordinary

variable {k : ℕ} (u : Ordinary k)

def size := u.s.input.length+u.l+1
def word := Stream.saved u.s.input u.digits
def reply (hk : Stream.Holds k) :=
  answer u.word (Stream.capacity k u.s.input.length) (u.s.path hk (u.l+1) u.digits)

def Task (hk : Stream.Holds k) := Computes (fun i : Ordinary k => i.s.oracle)
  size word (fun i => (i.reply hk).bits)

lemma input_bound (k : ℕ) : Sized (size (k:=k)) word := by
  obtain ⟨a,b,h⟩ := (Stream.input_poly k).majorant
  refine ⟨a+1,b+1, fun i => le_trans ?_ (h i.size)⟩
  change (word i).length ≤ Stream.inputBound k i.size
  rw [word,Stream.length_saved]
  unfold Stream.inputBound Stream.capacity size
  gcongr <;> omega

theorem implement (hk : Stream.Holds k) (ht : Task hk) :
    ∃ (Q : Type) (_ : Fintype Q) (F : Block 3 Q) (a b : ℕ),
      ∀ s : Instance, Stream.OnWord F (s.path hk) a b := by
  obtain ⟨Q,hQ,F,f,hf,hF⟩ := extract
    (n:=fun i : Ordinary k => i.s.n) (I:=fun i => i.s.I) (A:=fun i => i.reply hk)
    (fun i => i.s.hn) ht
  obtain ⟨a,b,h⟩ := hf.clock
  refine ⟨Q,hQ,F,a,b,?_⟩
  intro s l x
  let i : Ordinary k := ⟨s,l,x⟩
  obtain ⟨t,ht,he⟩ := hF i
  exact ⟨(i.reply hk).store,t,he,answer_ok _ _ _,ht.trans (h i)⟩

end Ordinary
end
end BasisSampling.Program.Tape

-- CorrectionInput
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

structure Repair where
  s : Instance
  value : Option (Fin (2^s.repairTable.bits))

namespace Repair

variable (u : Repair)

def size := 2^((u.s.input.length+2)^2)
def word : Bits :=
  match u.value with
  | none => false :: u.s.input
  | some i => true :: (u.s.input ++ Stream.bitRow (Stream.fresh u.s.repairTable.bits i))

def reply : Answer :=
  answer u.s.input u.s.repairTable.bits
    (u.value.bind fun i => Stream.decode u.s.repairTable i.val)

def Task := Computes (fun i : Repair => i.s.oracle) size word (fun i => i.reply.bits)

set_option exponentiation.threshold 1024 in
lemma input_bound : Sized size word := by
  have hw : Short size (fun i => i.s.repairTable.bits) := by
    refine ⟨1,624,fun i => ?_⟩
    rw [one_mul]
    apply i.s.repair_width.trans
    unfold size
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  have hx : Short size (fun i => i.s.input.length) := by
    refine (Short.arg size).below (fun i => ?_)
    have hc := Scale.self (show 1 ≤ i.s.input.length+2 by omega)
    unfold Scale at hc
    rw [one_mul] at hc
    exact (Nat.le_add_right _ 2).trans hc
  apply ((hx.add hw).add (.const _ 1)).below
  intro i
  cases h : i.value <;> simp [word,h,Stream.row_length]

theorem implement (ht : Task) :
    ∃ (Q : Type) (_ : Fintype Q) (T : Block 3 Q) (K : ℕ),
      ∀ s : Instance, Stream.OnTrial T s.repairTable K := by
  obtain ⟨Q,hQ,T,f,hf,hT⟩ := extract
    (n:=fun i : Repair => i.s.n) (I:=fun i => i.s.I) (A:=reply)
    (fun i => i.s.hn) ht
  obtain ⟨K,h⟩ := Short.rare (L:=fun i : Repair => i.s.input.length) hf
  refine ⟨Q,hQ,T,K,fun s => ⟨?_,?_⟩⟩
  · obtain ⟨v,hv,he⟩ := hT ⟨s,none⟩
    exact ⟨v,he,(h ⟨s,none⟩).weaken hv⟩
  · intro j
    let i : Repair := ⟨s,some j⟩
    obtain ⟨v,hv,he⟩ := hT i
    exact ⟨i.reply.store,v,he,answer_ok _ _ _,(h i).weaken hv⟩

end Repair
end
end BasisSampling.Program.Tape

-- TwoComputations
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

theorem reduce_to_computations {k : ℕ} (hk : Stream.Holds k)
    (h : Ordinary.Task hk) (g : Repair.Task) : Atlas500.GroupC.TCS2861 := by
  obtain ⟨Q,hQ,F,a,b,hF⟩ := Ordinary.implement hk h
  obtain ⟨R,hR,T,K,hT⟩ := Repair.implement g
  apply reduce_to_words F T k a b K hk
  intro n hn I p hm hp
  let s : Instance := ⟨n,hn,I,p,hm,hp⟩
  exact ⟨fun _ => hF s,s.listing,s.unique,s.full,hT s⟩

theorem sufficient (h : ∀ k (hk : Stream.Holds k), Ordinary.Task hk)
    (g : Repair.Task) : Atlas500.GroupC.TCS2861 := by
  obtain ⟨k,hk⟩ := Stream.accommodates
  exact reduce_to_computations hk (h k hk) g
end
end BasisSampling.Program.Tape

-- QueryWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def queryBit : Atomic 3 := fun x _ _ =>
  (![.keep,.pop,.keep,.keep],.queryBit ((x 1).getD false))
def response : Atomic 3 := fun _ b _ => (![.keep,.push b,.keep,.keep],.wait)
def query := seqBlock (loop (nonempty 1) (atom queryBit)) (seqBlock submit (atom response))

variable (D : Oracle) (b : Bool)

lemma enqueue (x w v : Bits) (i : Bool) :
    Exec (atom queryBit) D (four [] (i::x) [] v w b) (four [] x [] v (i::w) b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma queue_iter (x w v : Bits) :
    Iter (nonempty 1) (atom queryBit) D (four [] x [] v w b)
      (four [] [] [] v (x.reverse++w) b) (2*x.length+1) := by
  induction x generalizing w with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g:=nonempty 1) (fun _ => rfl) (enqueue D b x w v i) (ih (i::w))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h

lemma respond (x v : Bits) :
    Exec (seqBlock submit (atom response)) D (four [] [] [] v x.reverse b)
      (work [D x] v (D x)) 2 := by
  refine Exec.then_do (b:=work [] v (D x)) (t:=1) (u:=1) ?_ ?_
  · apply exec_atom
    intro r
    refine store_eq ?_ rfl ?_ rfl
    · intro j; rfl
    · exact congrArg D (List.reverse_reverse x)
  · apply exec_atom
    intro r
    refine store_eq ?_ rfl rfl rfl
    intro j; fin_cases j <;> rfl

theorem query_exec (x v : Bits) :
    Exec query D (work x v b) (work [D x] v (D x)) (2*x.length+3) := by
  have hh := (queue_iter D b x [] v).exec
  rw [List.append_nil] at hh
  exact hh.then_do (respond D b x v)

lemma Computes.ask (h : Computes O L x y) :
    Computes O L x (fun i => [O i (y i)]) := by
  apply h.seq
  exact ⟨Short.const L 1,_,inferInstance,query,_,
    ((Short.const L 2).mul h.size).add (.const L 3),
    fun i v c => ⟨_,_,le_rfl,query_exec (O i) c (y i) v⟩⟩
end
end BasisSampling.Program.Tape

-- InspectWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def inspect (f : Option Bool → Bool) : Guard 3 := fun x _ _ => f (x 1)
def bitOut (b : Bool) := seqBlock clear (atom (Stream.tag b))
def testHead (f : Option Bool → Bool) := branch (inspect f) (bitOut true) (bitOut false)

lemma bit_out (D : Oracle) (x v : Bits) (b c : Bool) :
    Exec (bitOut c) D (work x v b) (work [c] v b) (2*x.length+2) :=
  (clear_iter D b [] x [] v).exec.then_do (prefix_exec D b [] v c)

lemma test_head (D : Oracle) (x v : Bits) (b : Bool) (f : Option Bool → Bool) :
    Exec (testHead f) D (work x v b) (work [f x.head?] v b) (2*x.length+3) := by
  cases h : f x.head? with
  | false => exact exec_branch_right (fun _ => h) (bit_out D x v b false)
  | true => exact exec_branch_left (fun _ => h) (bit_out D x v b true)

lemma Computes.test (h : Computes O L x y) (f : Option Bool → Bool) :
    Computes O L x (fun i => [f (y i).head?]) :=
  h.seq ⟨Short.const L 1,_,inferInstance,testHead f,_,
    ((Short.const L 2).mul h.size).add (.const L 3),
    fun i v b => ⟨b,_,le_rfl,test_head (O i) (y i) v b f⟩⟩

lemma Computes.head {p : ι → Bool} (h : Computes O L x (fun i => p i::y i)) :
    Computes O L x (fun i => [p i]) :=
  h.test (fun b => b.getD false)

lemma Computes.nonempty (h : Computes O L x y) :
    Computes O L x (fun i => [!(y i).isEmpty]) := by
  apply (h.test Option.isSome).congr
  intro i
  cases y i <;> rfl

lemma Computes.restrict (h : Computes O L x y) (p : ι → Prop) :
    Restricted O L x y p := h.reindex Subtype.val

lemma Computes.choose {p : ι → Bool} (h : Computes O L x (fun i => [p i]))
    (hx : Sized L x) (ht : Computes O L x y) (hf : Computes O L x z) :
    Computes O L x (fun i => if p i then y i else z i) := by
  apply h.casesOnBit hx
  · apply (ht.reindex Subtype.val).congr
    intro i
    exact (if_pos i.property).symm
  · apply (hf.reindex Subtype.val).congr
    intro i
    exact (if_neg (by simp [i.property])).symm

lemma Computes.push {p : ι → Bool} (h : Computes O L x (fun i => [p i]))
    (hx : Sized L x) (hy : Computes O L x y) :
    Computes O L x (fun i => p i :: y i) := by
  apply (h.choose hx (hy.cons true) (hy.cons false)).congr
  intro i
  cases p i <;> rfl
end
end BasisSampling.Program.Tape

-- ConsumeBits
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

abbrev Steps (z : ι → Bits) := Stages (fun i => (z i).length)
def pending (z : ι → Bits) (s : ι → ℕ → Bits) (i : ι) (j : ℕ) :=
  frame ((z i).drop j) (s i j)

lemma Computes.checkList (h : Computes O L x (fun i => frame (y i) (z i)))
    (hx : Sized L x) :
    Computes O L x (fun i => decide (0 < (y i).length) :: frame (y i) (z i)) := by
  apply (h.left.nonempty.push hx h).congr
  intro i
  cases y i <;> rfl

lemma stage_tick {s : ι → ℕ → Bits}
    (hs : Sized (fun j : Steps z => L j.1) (fun j => pending z s j.1 j.2.val))
    (h : Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => pending z s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => trace (fun i => (z i).length) (pending z s) j.1 j.2.val)
      (fun j => trace (fun i => (z i).length) (pending z s) j.1 (j.2.val+1)) := by
  have hp := Computes.refl (fun j : Steps z => O j.1) hs
  have he := hp.left.tail.pair h hs
  have hh : Sized (fun j : Steps z => L j.1)
      (fun j => trace (fun i => (z i).length) (pending z s) j.1 j.2.val) :=
    Short.add hs (.const _ 1)
  apply (Computes.refl (fun j : Steps z => O j.1) hh).tail.seq
  apply (he.checkList hs).congr
  intro j
  simp only [trace,flagged,pending,List.tail_drop,List.length_drop,tsub_pos_iff_lt]

theorem Computes.consume (hz : Computes O L x z) (hx : Sized L x) (s : ι → ℕ → Bits)
    (start : Computes O L x (fun i => s i 0))
    (hs : Sized (fun j : Steps z => L j.1) (fun j => s j.1 j.2.val))
    (hd : Sized L (fun i => s i (z i).length))
    (step : Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => pending z s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    Computes O L x (fun i => s i (z i).length) := by
  have old : Sized (fun j : Steps z => L j.1) (fun j => pending z s j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex hz.size Sigma.fst).below (fun j => by simp)
  have last : Sized L (fun i => pending z s i (z i).length) := by
    apply sized_frame _ hd
    exact Short.below hz.size (fun i => by simp)
  have first : Computes O L x (fun i => trace (fun j => (z j).length) (pending z s) i 0) := by
    apply ((hz.pair start hx).checkList hx).congr
    intro i
    simp [trace,flagged,pending]
  have h := Computes.iterate (pending z s) hz.size first last (stage_tick old step)
  exact h.right
end
end BasisSampling.Program.Tape

-- AppendWords
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def accumulate (y z : ι → Bits) (i : ι) (k : ℕ) :=
  ((y i).take k).reverse ++ z i

lemma accum_size (hy : Sized L y) (hz : Sized L z) (e : κ → ι) (j : κ → ℕ) :
    Sized (fun i => L (e i)) (fun i => accumulate y z (e i) (j i)) := by
  refine ((Short.add hy hz).reindex e).below ?_
  intro i
  simp only [accumulate,List.length_append,List.length_reverse,List.length_take]
  exact Nat.add_le_add_right (min_le_right _ _) _

lemma drop_head (x : Bits) (j : Fin x.length) :
    ((x.drop j.val).head?).getD false = x[j.val] := by
  rw [List.drop_eq_getElem_cons j.isLt]
  rfl

theorem Computes.reverseAppend (h : Computes O L x y) (hz : Computes O L x z)
    (hx : Sized L x) : Computes O L x (fun i => (y i).reverse ++ z i) := by
  have hs : Sized (fun j : Steps y => L j.1) (fun j => accumulate y z j.1 j.2.val) :=
    accum_size h.size hz.size (fun j : Steps y => j.1) (fun j => j.2.val)
  have old : Sized (fun j : Steps y => L j.1)
      (fun j => pending y (accumulate y z) j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex h.size Sigma.fst).below (fun j => by simp)
  have he := Computes.refl (fun j : Steps y => O j.1) old
  have step : Computes (fun j : Steps y => O j.1) (fun j => L j.1)
      (fun j => pending y (accumulate y z) j.1 j.2.val)
      (fun j => accumulate y z j.1 (j.2.val+1)) := by
    apply ((he.left.test (fun b => b.getD false)).push old he.right).congr
    intro j
    rw [drop_head]
    unfold accumulate
    rw [List.take_succ_eq_append_getElem j.2.isLt,List.reverse_append]
    rfl
  have first : Computes O L x (fun i => accumulate y z i 0) := by simpa [accumulate] using hz
  have last : Sized L (fun i => accumulate y z i (y i).length) :=
    accum_size h.size hz.size id (fun i => (y i).length)
  simpa only [accumulate,List.take_length] using h.consume hx _ first hs last step

lemma Computes.reverse (h : Computes O L x y) (hx : Sized L x) :
    Computes O L x (fun i => (y i).reverse) :=
  (h.reverseAppend (Computes.constant O hx []) hx).congr (fun _ => List.append_nil _)

lemma Computes.append (h : Computes O L x y) (hz : Computes O L x z)
    (hx : Sized L x) : Computes O L x (fun i => y i ++ z i) :=
  ((h.reverse hx).reverseAppend hz hx).congr (fun i => by rw [List.reverse_reverse])
end
end BasisSampling.Program.Tape

-- UnaryLength
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

open Rare

def Unary (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (f : ι → ℕ) :=
  Computes O L x (fun i => marks (f i))

lemma Unary.short (h : Unary O L x f) : Short L f := by
  have hh := Computes.size h
  simpa only [Sized,marks,List.length_replicate] using hh

lemma Unary.constant (O : ι → Oracle) (hx : Sized L x) (c : ℕ) :
    Unary O L x (fun _ => c) :=
  Computes.constant O hx (marks c)

lemma Unary.add (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => f i + g i) := by
  apply (Computes.append h k hx).congr
  intro i
  simp only [marks,List.replicate_add]

lemma Unary.succ (h : Unary O L x f) : Unary O L x (fun i => f i + 1) :=
  Computes.cons h false

lemma Computes.length (h : Computes O L x y) (hx : Sized L x) :
    Unary O L x (fun i => (y i).length) := by
  let s := fun (_ : ι) (j : ℕ) => marks j
  have hd : Sized L (fun i => s i (y i).length) := by
    simpa only [Sized,s,marks,List.length_replicate] using h.size
  have hs : Sized (fun j : Steps y => L j.1) (fun j => s j.1 j.2.val) := by
    refine (Short.reindex h.size (fun j : Steps y => j.1)).below ?_
    intro j
    simp only [s,marks,List.length_replicate]
    exact j.2.isLt.le
  apply h.consume hx s (Computes.constant O hx []) hs hd
  have hp : Sized (fun j : Steps y => L j.1)
      (fun j => pending y s j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex h.size Sigma.fst).below (fun j => by simp)
  exact (Computes.refl (fun j : Steps y => O j.1) hp).right.cons false
end
end BasisSampling.Program.Tape

-- Substring
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

open Rare

lemma Computes.dropBy (h : Computes O L x y) (hf : Unary O L x f) (hx : Sized L x) :
    Computes O L x (fun i => (y i).drop (f i)) := by
  let z := fun i => marks (f i)
  let s := fun i (j : ℕ) => (y i).drop j
  have hs : Sized (fun j : Steps z => L j.1) (fun j => s j.1 j.2.val) :=
    (Short.reindex h.size Sigma.fst).below (fun j => by simp [s])
  have hd : Sized L (fun i => s i (z i).length) :=
    Short.below h.size (fun i => by simp [s])
  have hp : Sized (fun j : Steps z => L j.1)
      (fun j => pending z s j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex (Computes.size hf) Sigma.fst).below (fun j => by simp [z])
  have hi : Computes O L x (fun i => s i 0) := by simpa [s] using h
  have hb : Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => pending z s j.1 j.2.val) (fun j => s j.1 (j.2.val+1)) := by
    apply (Computes.refl (fun j : Steps z => O j.1) hp).right.tail.congr
    intro j
    simp [s,List.tail_drop]
  simpa only [s,z,marks,List.length_replicate] using Computes.consume hf hx s hi hs hd hb

lemma Unary.sub (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => f i - g i) := by
  apply (Computes.dropBy h k hx).congr
  intro i
  simp [marks,List.drop_replicate]

lemma Computes.takeBy (h : Computes O L x y) (hf : Unary O L x f) (hx : Sized L x) :
    Computes O L x (fun i => (y i).take (f i)) := by
  apply (((h.reverse hx).dropBy ((h.length hx).sub hf hx) hx).reverse hx).congr
  intro i
  rw [←List.reverse_take,List.reverse_reverse]
end
end BasisSampling.Program.Tape

-- ReadSize
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

open Rare
def countHeader : Atomic 3 := fun _ _ _ => (![.push false,.pop,.keep,.keep],.wait)
def readSize := seqBlock (loop haveBit (atom countHeader))
  (seqBlock clear (loop (nonempty 0) (atom moveIn)))

variable (D : Oracle) (b : Bool)

lemma count_one (u y v : Bits) :
    Exec (atom countHeader) D (four u (true::y) [] v [] b)
      (four (false::u) y [] v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma count_iter (k a : ℕ) (y v : Bits) :
    Iter haveBit (atom countHeader) D
      (four (marks a) (List.replicate k true ++ false::y) [] v [] b)
      (four (marks (a+k)) (false::y) [] v [] b) (2*k+1) := by
  induction k generalizing a with
  | zero => exact .stop (fun _ => rfl)
  | succ k ih =>
    have h := Iter.step (g:=haveBit) (fun _ => rfl)
      (count_one D b (marks a) (List.replicate k true ++ false::y) v) (ih (a+1))
    rw [show a+(k+1)=a+1+k by omega,show 2*(k+1)+1 = 1+(2*k+1)+1 by omega]
    exact h

lemma size_exec (k : ℕ) (y v : Bits) :
    Exec readSize D (work (List.replicate k true ++ false::y) v b)
      (work (marks k) v b) (4*k+2*y.length+5) := by
  have hc := (count_iter D b k 0 y v).exec
  rw [zero_add] at hc
  have hh := (clear_iter D b (marks k) (false::y) [] v).exec
  rw [List.length_cons] at hh
  have hp := (in_iter D b (marks k) [] [] v).exec
  simp only [marks,List.reverse_replicate,List.length_replicate,List.append_nil] at hp
  rw [show 4*k+2*y.length+5=(2*k+1)+((2*(y.length+1)+1)+(2*k+1)) by omega]
  exact hc.then_do (hh.then_do hp)

lemma Computes.header (h : Computes O L x (fun i => List.replicate (f i) true ++ false::y i)) :
    Unary O L x f := by
  have hf : Short L f := Short.below h.size (fun i => by simp)
  have hy : Sized L y := Short.below h.size (fun i => by simp; omega)
  apply h.seq
  refine ⟨?_,_,inferInstance,readSize,_,
    (((Short.const L 4).mul hf).add ((Short.const L 2).mul hy)).add (.const L 5),
    fun i v c => ⟨c,_,le_rfl,size_exec (O i) c (f i) (y i) v⟩⟩
  simpa only [Sized,marks,List.length_replicate] using hf
end
end BasisSampling.Program.Tape

-- Unpack
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Computes.unpack (h : Computes O L x (fun i => pack (y i) ++ z i))
    (hx : Sized L x) : Computes O L x y ∧ Computes O L x z := by
  have hh : Computes O L x
      (fun i => List.replicate (y i).length true ++ false::(y i ++ z i)) := by
    simpa only [pack,List.append_assoc,List.cons_append] using h
  have hf := hh.header
  have hw : Computes O L x (fun i => y i ++ z i) := by
    apply (hh.dropBy hf.succ hx).congr
    intro i
    rw [← List.singleton_append,← List.append_assoc]
    convert List.drop_left (l₁:=List.replicate (y i).length true ++ [false]) (l₂:=y i ++ z i) using 2
    simp
  constructor
  · apply (hw.takeBy hf hx).congr
    exact fun i => List.take_left
  · apply (hw.dropBy hf hx).congr
    exact fun i => List.drop_left

lemma Computes.code (h : Computes O L x (fun i => codeNat (f i) ++ y i))
    (hx : Sized L x) :
    Computes O L x (fun i => bin (f i)) ∧ Computes O L x y :=
  Computes.unpack (y:=fun i => bin (f i)) h hx

lemma Computes.rational {r : ι → ℚ}
    (h : Computes O L x (fun i => ratBits (r i) ++ z i)) (hx : Sized L x) :
    Computes O L x (fun i => [decide ((r i).num < 0)]) ∧
    Computes O L x (fun i => bin (r i).num.natAbs) ∧
    Computes O L x (fun i => bin (r i).den) ∧ Computes O L x z := by
  have hh : Computes O L x (fun i => decide ((r i).num < 0) ::
      (codeNat (r i).num.natAbs ++ (codeNat (r i).den ++ z i))) := by
    simpa only [ratBits,intBits,List.append_assoc,List.cons_append] using h
  obtain ⟨hn,hd⟩ := hh.uncons.code hx
  exact ⟨hh.head,hn,hd.code hx⟩

end
end BasisSampling.Program.Tape

-- CountedLoop
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare

def SmallTrace (L f : ι → ℕ) (s : ι → ℕ → Bits) :=
  ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i ≤ f (p i)) →
    Sized (fun i => L (p i)) (fun i => s (p i) (j i))

def cellWord (x : ι → Bits) (s : ι → ℕ → Bits) (i : ι) (j : ℕ) :=
  frame (x i) (frame (marks j) (s i j))

lemma marks_size (hf : Short L f) : Sized L (fun i => marks (f i)) := by
  simpa only [Sized,marks,List.length_replicate] using hf

theorem Unary.forNat (hf : Unary O L x f) (hx : Sized L x) (s : ι → ℕ → Bits)
    (start : Computes O L x (fun i => s i 0)) (bounded : SmallTrace L f s)
    (body : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < f (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => s (p i) (j i)) →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => s (p i) (j i+1))) :
    Computes O L x (fun i => s i (f i)) := by
  let z := fun i => marks (f i)
  let a := cellWord x s
  have he (i : ι) : (z i).length = f i := List.length_replicate
  let p : Steps z → ι := Sigma.fst
  let j : Steps z → ℕ := fun t => t.2.val
  have hj : ∀ t, j t < f (p t) := fun t => (he t.1) ▸ t.2.isLt
  have hi : Computes O L x (fun i => a i 0) :=
    (Computes.refl O hx).pair ((Computes.constant O hx []).pair start hx) hx
  have hs : Sized (fun t => L (p t)) (fun t => a (p t) (j t)) :=
    sized_frame (Short.reindex hx p) (sized_frame
      (marks_size ((hf.short.reindex p).below (fun t => (hj t).le)))
      (bounded p j (fun t => (hj t).le)))
  have hd : Sized L (fun i => a i (z i).length) := by
    simp only [he]
    exact sized_frame hx (sized_frame (marks_size hf.short) (bounded id f (fun _ => le_rfl)))
  let w := fun t => pending z a (p t) (j t)
  have hw : Sized (fun t => L (p t)) w := by
    apply sized_frame _ hs
    exact (Short.reindex (Computes.size hf) p).below (fun t => by simp [z])
  have ht := (Computes.refl (fun t => O (p t)) hw).right
  have hc : Unary (fun t => O (p t)) (fun t => L (p t)) w j := ht.right.left
  have h := body p j hj hw ht.left hc ht.right.right
  have step := ht.left.pair (Computes.pair hc.succ h hw) hw
  have done := Computes.consume hf hx a hi hs hd step
  change Computes O L x (fun i => a i (z i).length) at done
  simp only [he] at done
  exact done.right.right

end
end BasisSampling.Program.Tape

-- CounterMath
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare

lemma Unary.after (h : Unary O L y f) (k : Computes O L x y) : Unary O L x f :=
  k.seq h

lemma Unary.reindex (h : Unary O L x f) (p : κ → ι) :
    Unary (fun t => O (p t)) (fun t => L (p t)) (fun t => x (p t))
      (fun t => f (p t)) := Computes.reindex h p

lemma Unary.congr (h : Unary O L x f) (he : ∀ i, f i = g i) : Unary O L x g :=
  (funext he : f = g) ▸ h

lemma Unary.mul (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => f i * g i) := by
  apply h.forNat hx (fun i j => marks (j * g i))
  · simpa only [Unary,zero_mul] using Unary.constant O hx 0
  · intro κ p j hj
    exact marks_size (((h.short.mul k.short).reindex p).below
      (fun t => Nat.mul_le_mul_right _ (hj t)))
  · intro κ p j _ w hw hi _ hs
    have hh : Unary (fun t => O (p t)) (fun t => L (p t)) w (fun t => j t*g (p t)) := hs
    exact (hh.add ((k.reindex p).after hi) hw).congr (fun _ => (Nat.succ_mul _ _).symm)

lemma Unary.pow (h : Unary O L x f) (hx : Sized L x) (m : ℕ) :
    Unary O L x (fun i => f i ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using Unary.constant O hx 1
  | succ m ih => exact (ih.mul h hx).congr (fun _ => (pow_succ _ _).symm)

lemma Unary.lt (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Computes O L x (fun i => [decide (f i < g i)]) := by
  apply (Computes.nonempty (k.sub h hx)).congr
  intro i
  by_cases e : f i < g i
  · obtain ⟨m,hm⟩ : ∃ m, g i - f i = m+1 := ⟨g i - f i - 1, by omega⟩
    simp [e,marks,hm,List.replicate_succ]
  · simp [e,marks,show g i - f i = 0 by omega]

lemma Unary.le (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Computes O L x (fun i => [decide (f i ≤ g i)]) := by
  apply (h.lt k.succ hx).congr
  intro i; simp

lemma Computes.bitAt (h : Computes O L x y) (hj : Unary O L x f) (hx : Sized L x) :
    Computes O L x (fun i => [(y i)[f i]?.getD false]) := by
  apply ((h.dropBy hj hx).test (fun b => b.getD false)).congr
  intro i; simp [List.head?_drop]

end
end BasisSampling.Program.Tape

-- SmallNat
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare

def high (n j : ℕ) := n / 2^(n.log2+1-j)
lemma bin_len (n : ℕ) : (bin n).length = n.log2+1 := by simp [bin]
lemma high_zero (n : ℕ) : high n 0 = 0 := Nat.div_eq_of_lt Nat.lt_log2_self
lemma high_full (n : ℕ) : high n (bin n).length = n := by simp [high,bin_len]
lemma high_step (n j : ℕ) (hj : j < (bin n).length) :
    high n (j+1) = high n j + high n j + if (bin n)[j]?.getD false then 1 else 0 := by
  rw [bin_len] at hj
  have hb : (bin n)[j]? = some (n.testBit (n.log2-j)) := by
    unfold bin
    rw [List.getElem?_map,List.getElem?_reverse (by simpa using hj),
      List.length_range,List.getElem?_range (by omega)]
    rfl
  have hd : high n (j+1) / 2 = high n j := by
    unfold high
    rw [Nat.div_div_eq_div_mul,←pow_succ,show n.log2+1-(j+1)+1=n.log2+1-j by omega]
  have he : n / 2^(n.log2-j) = high n (j+1) := by
    unfold high; rw [show n.log2+1-(j+1) = n.log2-j by omega]
  rw [hb,Option.getD_some,Nat.testBit_eq_decide_div_mod_eq,he]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

lemma Computes.smallNat (h : Computes O L x (fun i => bin (f i))) (hx : Sized L x)
    (hf : Short L f) : Unary O L x f := by
  have g : Unary O L x (fun i => high (f i) (bin (f i)).length) := by
    apply (h.length hx).forNat hx (fun i j => marks (high (f i) j))
    · simp only [high_zero]
      exact Computes.constant O hx []
    · intro κ p j _
      exact marks_size ((hf.reindex p).below (fun _ => Nat.div_le_self _ _))
    · intro κ p j hj w hw hi hc hs
      have hh : Unary (fun t => O (p t)) (fun t => L (p t)) w
          (fun t => high (f (p t)) (j t)) := hs
      have bit := (hi.seq (h.reindex p)).bitAt hc hw
      have v : Unary (fun t => O (p t)) (fun t => L (p t)) w
          (fun t => if (bin (f (p t)))[j t]?.getD false then 1 else 0) := by
        apply (bit.choose hw (Computes.constant _ hw [false]) (Computes.constant _ hw [])).congr
        intro t; by_cases e : (bin (f (p t)))[j t]?.getD false = true <;> simp [e,marks]
      exact ((hh.add hh hw).add v hw).congr (fun t => (high_step _ _ (hj t)).symm)
  exact g.congr (fun _ => high_full _)

end
end BasisSampling.Program.Tape

-- InputScan
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare
variable {s : ι → Instance}

def fields (u : Instance) := List.ofFn (fun j => ratBits (u.p j))
def rest (u : Instance) (z : Bits) (j : ℕ) := ((fields u).drop j).flatten ++ z

lemma next_field (u : Instance) (z : Bits) (j : Fin u.n) :
    rest u z j.val = ratBits (u.p j) ++ rest u z (j.val+1) := by
  have hj : j.val < (fields u).length := by simp [fields]
  unfold rest
  rw [List.drop_eq_getElem_cons hj,List.flatten_cons,List.append_assoc]
  simp [fields]

lemma rest_le (u : Instance) (z : Bits) (j : ℕ) :
    (rest u z j).length ≤ (u.input ++ z).length := by
  have eq := congrArg List.flatten (List.take_append_drop j (fields u))
  rw [List.flatten_append] at eq
  unfold rest
  rw [List.length_append,List.length_append]
  apply Nat.add_le_add_right
  change _ ≤ (codeNat u.n ++ (fields u).flatten).length
  rw [List.length_append,←eq,List.length_append]
  omega

lemma Computes.ground (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) :
    Unary O L x (fun i => (s i).n) ∧
    Computes O L x (fun i => rest (s i) (z i) 0) := by
  have hh : Computes O L x (fun i => codeNat (s i).n ++ rest (s i) (z i) 0) := by
    simpa only [Instance.input,encode,rest,fields,List.drop_zero,List.append_assoc] using h
  obtain ⟨hb,hr⟩ := hh.code hx
  refine ⟨hb.smallNat hx (Short.below h.size ?_),hr⟩
  intro i
  rw [List.length_append]
  exact (dimension_le (s i).p).trans (Nat.le_add_right _ _)

lemma Computes.skipFields (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) (hj : Unary O L x f) (he : ∀ i, f i ≤ (s i).n) :
    Computes O L x (fun i => rest (s i) (z i) (f i)) := by
  apply hj.forNat hx (fun i j => rest (s i) (z i) j) (h.ground hx).2
  · intro κ p j _
    exact (Short.reindex h.size p).below (fun t => rest_le _ _ _)
  · intro κ p j hj w hw _ _ hs
    let a := fun t => (⟨j t,(hj t).trans_le (he (p t))⟩ : Fin (s (p t)).n)
    have hh := hs.congr (fun t => next_field (s (p t)) (z (p t)) (a t))
    exact (hh.rational hw).2.2.2

lemma Computes.trailing (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) : Computes O L x z := by
  apply (h.skipFields hx (h.ground hx).1 (fun _ => le_rfl)).congr
  intro i
  unfold rest
  rw [List.drop_eq_nil_of_le (by simp [fields]),List.flatten_nil,List.nil_append]

lemma Computes.coordinate (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Computes O L x (fun i => [decide (((s i).p (j i)).num < 0)]) ∧
    Computes O L x (fun i => bin ((s i).p (j i)).num.natAbs) ∧
    Computes O L x (fun i => bin ((s i).p (j i)).den) := by
  have hs := h.skipFields hx hj (fun i => (j i).isLt.le)
  have hh := (hs.congr (fun i => next_field (s i) (z i) (j i))).rational hx
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

end
end BasisSampling.Program.Tape

-- InputParts
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
set_option maxHeartbeats 850000
variable {s : ι → Instance}

lemma Computes.separate (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) :
    Computes O L x (fun i => (s i).input) ∧ Computes O L x z := by
  have ht := h.trailing hx
  refine ⟨?_,ht⟩
  have hl := (h.length hx).sub (ht.length hx) hx
  apply (h.takeBy hl hx).congr
  intro i
  simp only [List.length_append,Nat.add_sub_cancel]
  exact List.take_left

namespace Ordinary
lemma read (k : ℕ) :
    Computes (fun i : Ordinary k => i.s.oracle) size word (fun i => i.s.input) ∧
    Computes (fun i : Ordinary k => i.s.oracle) size word
      (fun i => Stream.history (i.l+1) i.digits) :=
  by
    have h : Computes (fun i : Ordinary k => i.s.oracle) size word
        (fun i => i.s.input ++ Stream.history (i.l+1) i.digits) := by
      apply (Computes.refl (fun i : Ordinary k => i.s.oracle) (input_bound k)).congr
      intro i; unfold word Stream.saved; rfl
    exact h.separate (input_bound k)
end Ordinary

namespace Repair

def randomness (u : Repair) : Bits :=
  match u.value with
  | none => []
  | some i => Stream.bitRow (Stream.fresh u.s.repairTable.bits i)

lemma tagged (u : Repair) : u.word = (u.value.isSome :: (u.s.input ++ u.randomness)) := by
  unfold word randomness
  cases u.value <;> simp

lemma read :
    Computes (fun i : Repair => i.s.oracle) size word (fun i => [i.value.isSome]) ∧
    Computes (fun i : Repair => i.s.oracle) size word (fun i => i.s.input) ∧
    Computes (fun i : Repair => i.s.oracle) size word randomness := by
  have hh := (Computes.refl (fun i : Repair => i.s.oracle) input_bound).congr tagged
  exact ⟨hh.head,hh.uncons.separate input_bound⟩

end Repair
end
end BasisSampling.Program.Tape

-- Gates
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Gate (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (p : ι → Bool) :=
  Computes O L x (fun i => [p i])
namespace Gate
variable {p q r : ι → Bool}

lemma cong (h : Gate O L x p) (e : ∀ i, p i = q i) : Gate O L x q :=
  (funext e : p = q) ▸ h

lemma map (h : Gate O L x p) (u : Bool → Bool) : Gate O L x (fun i => u (p i)) :=
  Computes.test h (fun a => u (a.getD false))

lemma choose (h : Gate O L x p) (hx : Sized L x) (t : Gate O L x q) (e : Gate O L x r) :
    Gate O L x (fun i => if p i then q i else r i) := by
  apply (Computes.choose h hx t e).congr
  intro i
  cases hp : p i <;> simp [hp]

lemma two (h : Gate O L x p) (k : Gate O L x q) (hx : Sized L x) (u : Bool → Bool → Bool) :
    Gate O L x (fun i => u (p i) (q i)) := by
  apply (h.choose hx (k.map (u true)) (k.map (u false))).cong
  intro i; cases p i <;> rfl

lemma three (h : Gate O L x p) (k : Gate O L x q) (a : Gate O L x r)
    (hx : Sized L x) (u : Bool → Bool → Bool → Bool) :
    Gate O L x (fun i => u (p i) (q i) (r i)) := by
  apply (h.choose hx (k.two a hx (u true)) (k.two a hx (u false))).cong
  intro i; cases p i <;> rfl

end Gate

theorem Unary.tabulate (hf : Unary O L x f) (hx : Sized L x) (b : ι → ℕ → Bool)
    (read : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < f (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => b (p i) (j i))) :
    Computes O L x (fun i => (List.range (f i)).map (b i)) := by
  apply hf.forNat hx (fun i j => (List.range j).map (b i))
  · simpa only [List.range_zero,List.map_nil] using Computes.constant O hx []
  · intro κ p j hj
    exact (hf.short.reindex p).below (fun t => by simpa using hj t)
  · intro κ p j hj w hw hi hc hs
    apply (hs.append (read p j hj hw hi hc) hw).congr
    intro t; simp [List.range_succ]
end
end BasisSampling.Program.Tape

-- Significant
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare
def revBits (n k : ℕ) := (List.range k).map n.testBit

lemma bit_low (n k j : ℕ) (h : j < k) :
    (revBits n k)[j]?.getD false = n.testBit j := by
  rw [revBits,List.getElem?_map,List.getElem?_range h]
  rfl

lemma bit_absent (n j : ℕ) (h : n < 2^j) : n.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt h]
  rfl

def significant (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if n.testBit j then j+1 else significant n j

lemma significant_le (n k : ℕ) : significant n k ≤ k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [significant]; split <;> omega

lemma significant_full (n k : ℕ) (h : n < 2^k) : significant n k = n.log2+1 := by
  induction k with
  | zero =>
    have : n = 0 := by simpa using h
    subst n; rfl
  | succ k ih =>
    rw [significant]
    by_cases hx : n < 2^k
    · simp [bit_absent n k hx,ih hx]
    · have hp : n ≠ 0 := by
        intro e; subst n; exact hx (by positivity)
      have e := (Nat.log2_eq_iff hp).mpr ⟨le_of_not_gt hx,h⟩
      rw [←e,Nat.testBit_log2 hp,if_pos rfl]

theorem Computes.significantLength
    (h : Computes O L x (fun i => revBits (f i) (g i))) (hx : Sized L x)
    (hg : Unary O L x g) (ht : ∀ i, f i < 2^(g i)) :
    Unary O L x (fun i => (f i).log2+1) := by
  have v : Unary O L x (fun i => significant (f i) (g i)) := by
    apply hg.forNat hx (fun i j => marks (significant (f i) j))
    · exact Computes.constant O hx [false]
    · intro κ p j hj
      exact marks_size ((hg.succ.short.reindex p).below
        (fun i => (significant_le _ _).trans (Nat.add_le_add_right (hj i) 1)))
    · intro κ p j hj w hw hi hc hs
      have hh := (hi.seq (h.reindex p)).bitAt hc hw
      apply (hh.choose hw hc.succ hs).congr
      intro i
      rw [bit_low _ _ _ (hj i),significant]
      split <;> rfl
  exact v.congr (fun i => significant_full _ _ (ht i))
end
end BasisSampling.Program.Tape

-- BinaryNatural
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Natural (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (f : ι → ℕ) :=
  Computes O L x (fun i => bin (f i))

lemma rev_bin (n : ℕ) : (bin n).reverse = revBits n (n.log2+1) := by
  simp [bin,revBits,List.map_reverse]

lemma bit_padded (n k j : ℕ) (h : n < 2^k) :
    (revBits n k)[j]?.getD false = n.testBit j := by
  by_cases hj : j < k
  · exact bit_low n k j hj
  · have he := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj))
    rw [List.getElem?_eq_none (by simp [revBits]; omega),bit_absent _ _ he]
    rfl

namespace Natural

lemma reindex (h : Natural O L x f) (p : κ → ι) :
    Natural (fun t => O (p t)) (fun t => L (p t)) (fun t => x (p t))
      (fun t => f (p t)) := Computes.reindex h p

lemma after (h : Natural O L y f) (k : Computes O L x y) : Natural O L x f :=
  k.seq h

lemma congr (h : Natural O L x f) (e : ∀ i, f i = g i) : Natural O L x g :=
  (funext e : f = g) ▸ h

lemma const (O : ι → Oracle) (hx : Sized L x) (m : ℕ) : Natural O L x (fun _ => m) :=
  Computes.constant O hx (bin m)

lemma width (h : Natural O L x f) (hx : Sized L x) :
    Unary O L x (fun i => (f i).log2+1) :=
  (Computes.length h hx).congr (fun _ => bin_len _)

lemma bit (h : Natural O L x f) (hx : Sized L x) (k : Unary O L x g) :
    Gate O L x (fun i => (f i).testBit (g i)) := by
  apply ((Computes.reverse h hx).bitAt k hx).congr
  intro i
  rw [rev_bin,bit_padded _ _ _ Nat.lt_log2_self]

lemma normalize (hx : Sized L x) (hg : Unary O L x g)
    (ht : ∀ i, f i < 2^(g i)) (hp : ∀ i, 0 < g i)
    (h : Computes O L x (fun i => revBits (f i) (g i))) : Natural O L x f := by
  have hw := h.significantLength hx hg ht
  apply ((h.takeBy hw hx).reverse hx).congr
  intro i
  have hh : (f i).log2+1 ≤ g i := by
    by_cases hz : f i = 0
    · rw [hz]; exact hp i
    · exact (Nat.log2_lt hz).mpr (ht i)
  apply List.reverse_inj.mp
  rw [List.reverse_reverse,rev_bin,revBits,revBits,←List.map_take,List.take_range,min_eq_left hh]

theorem build (hx : Sized L x) (hg : Unary O L x g)
    (ht : ∀ i, f i < 2^(g i)) (hp : ∀ i, 0 < g i)
    (read : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < g (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => (f (p i)).testBit (j i))) :
    Natural O L x f :=
  normalize hx hg ht hp (hg.tabulate hx (fun i => (f i).testBit) read)

end Natural
end
end BasisSampling.Program.Tape

-- CarryLaw
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def carry (a b j : ℕ) := decide (2^j ≤ a % 2^j + b % 2^j)
def borrow (a b j : ℕ) := decide (a % 2^j < b % 2^j)
def majority (a b c : Bool) := if a == b then a else c
def parity (a b c : Bool) := (a ^^ b) ^^ c

lemma carry_next (a b j : ℕ) :
    carry a b (j+1) = majority (a.testBit j) (b.testBit j) (carry a b j) := by
  have ha := Nat.mod_lt a (by positivity : 0 < 2^j)
  have hb := Nat.mod_lt b (by positivity : 0 < 2^j)
  unfold carry majority
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=b),Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with ea|ea <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^j) with eb|eb <;>
    simp [ea,eb] <;> omega

lemma borrow_next (a b j : ℕ) :
    borrow a b (j+1) = majority (!(a.testBit j)) (b.testBit j) (borrow a b j) := by
  have ha := Nat.mod_lt a (by positivity : 0 < 2^j)
  have hb := Nat.mod_lt b (by positivity : 0 < 2^j)
  unfold borrow majority
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=b),Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with ea|ea <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^j) with eb|eb <;>
    simp [ea,eb] <;> omega

lemma sum_bit (a b j : ℕ) :
    (a+b).testBit j = parity (a.testBit j) (b.testBit j) (carry a b j) := by
  unfold parity carry
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div (by positivity : 0 < 2^j)]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with ea|ea <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^j) with eb|eb <;>
    by_cases h : 2^j ≤ a % 2^j + b % 2^j <;>
    simp [ea,eb,h] <;> omega

lemma borrow_sum (a b j : ℕ) : borrow (a+b) b j = carry a b j := by
  have ha := Nat.mod_lt a (by positivity : 0 < 2^j)
  have hb := Nat.mod_lt b (by positivity : 0 < 2^j)
  unfold borrow carry
  rw [Nat.add_mod]
  by_cases e : 2^j ≤ a % 2^j + b % 2^j
  · rw [Nat.mod_eq_sub_mod e,Nat.mod_eq_of_lt (by omega)]
    simp [e]; omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge e)]
    simp [e]

lemma difference_bit (a b j : ℕ) (h : b ≤ a) :
    (a-b).testBit j = parity (a.testBit j) (b.testBit j) (borrow a b j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,add_comm b d,sum_bit,borrow_sum]
  cases d.testBit j <;> cases b.testBit j <;> cases carry d b j <;> rfl
end
end BasisSampling.Program.Tape

-- Ripple
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
namespace Natural

variable {m : ι → ℕ}
theorem ripple (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x)
    (hm : Unary O L x m) (c : ℕ → ℕ → ℕ → Bool) (u : Bool → Bool → Bool → Bool)
    (zero : ∀ a b, c a b 0 = false)
    (next : ∀ a b j, c a b (j+1) = u (a.testBit j) (b.testBit j) (c a b j)) :
    Gate O L x (fun i => c (f i) (g i) (m i)) := by
  apply hm.forNat hx (fun i j => [c (f i) (g i) j])
  · apply (Computes.constant O hx [false]).congr
    intro i; simp [zero]
  · intro κ p j _
    exact Short.const _ 1
  · intro κ p j _ w hw hi hc hs
    have a := ((h.reindex p).after hi).bit hw hc
    have b := ((k.reindex p).after hi).bit hw hc
    exact (a.three b hs hw u).cong (fun i => (next _ _ _).symm)

lemma carryBit (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x)
    (hm : Unary O L x m) : Gate O L x (fun i => carry (f i) (g i) (m i)) :=
  h.ripple k hx hm carry majority (by simp [carry,Nat.mod_one]) carry_next

lemma borrowBit (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x)
    (hm : Unary O L x m) : Gate O L x (fun i => borrow (f i) (g i) (m i)) :=
  h.ripple k hx hm borrow (fun a b c => majority (!a) b c) (by simp [borrow,Nat.mod_one]) borrow_next

lemma less (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Gate O L x (fun i => decide (f i < g i)) := by
  apply (h.borrowBit k hx ((h.width hx).add (k.width hx) hx)).cong
  intro i
  have ha : f i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : g i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [borrow,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

end Natural
end
end BasisSampling.Program.Tape

-- BinaryAdd
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Gate.pickNat {p : ι → Bool} (h : Gate O L x p) (hx : Sized L x)
    (a : Natural O L x f) (b : Natural O L x g) :
    Natural O L x (fun i => if p i then f i else g i) := by
  apply (Computes.choose h hx a b).congr
  intro i
  cases e : p i <;> simp [e]

namespace Natural

lemma add (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i + g i) := by
  apply build hx ((h.width hx).add (k.width hx) hx).succ _ (fun _ => Nat.succ_pos _)
  · intro κ p j _ w hw hi hc
    have a := (h.reindex p).after hi
    have b := (k.reindex p).after hi
    exact ((a.bit hw hc).three (b.bit hw hc) (a.carryBit b hw hc) hw parity).cong
      (fun i => (sum_bit _ _ _).symm)
  · intro i
    have ha : f i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : g i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]; omega

lemma sub (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i - g i) := by
  apply build hx (h.width hx) (fun _ => lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self)
    (fun _ => Nat.succ_pos _)
  intro κ p j _ w hw hi hc
  have a := (h.reindex p).after hi
  have b := (k.reindex p).after hi
  have d := (a.bit hw hc).three (b.bit hw hc) (a.borrowBit b hw hc) hw parity
  apply ((a.less b hw).choose hw (q:=fun _ => false) (Computes.constant _ hw [false]) d).cong
  intro i
  by_cases e : f (p i) < g (p i)
  · simp [e,Nat.sub_eq_zero_of_le e.le]
  · simp [e,difference_bit _ _ _ (le_of_not_gt e)]

lemma equal (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Gate O L x (fun i => decide (f i = g i)) := by
  apply ((h.less k hx).two (k.less h hx) hx (fun a b => !(a || b))).cong
  intro i
  by_cases h₁ : f i < g i
  · simp [h₁,ne_of_lt h₁]
  by_cases h₂ : g i < f i
  · simp [h₂,ne_of_gt h₂]
  simp [show f i = g i by omega]

end Natural
end
end BasisSampling.Program.Tape

-- BinaryLoop
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Small (L f : ι → ℕ) := Short L (fun i => (f i).log2+1)

lemma Small.ofShort (h : Short L f) : Small L f :=
  (h.add (.const L 1)).below (fun _ => Nat.add_le_add_right (Nat.log2_le_self _) _)

lemma Small.ofBits (h : Short L g) (e : ∀ i, f i < 2^(g i)) : Small L f := by
  apply (h.add (.const L 1)).below
  intro i
  by_cases hz : f i = 0
  · rw [hz]; exact Nat.add_le_add_right (Nat.zero_le _) _
  exact Nat.add_le_add_right ((Nat.log2_lt hz).mpr (e i)).le 1

lemma Small.reindex (h : Small L f) (p : κ → ι) :
    Small (fun t => L (p t)) (fun t => f (p t)) := Short.reindex h p

lemma Small.below (h : Small L f) (e : ∀ i, g i ≤ f i) : Small L g :=
  Small.ofBits h (fun i => (e i).trans_lt Nat.lt_log2_self)

lemma Natural.small (h : Natural O L x f) : Small L f := by
  have b := Computes.size h
  simpa only [Small,Sized,bin_len] using b

theorem Unary.forValue (hf : Unary O L x f) (hx : Sized L x) (v : ι → ℕ → ℕ)
    (start : Natural O L x (fun i => v i 0)) (hg : Small L g)
    (bounded : ∀ i j, j ≤ f i → v i j ≤ g i)
    (body : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < f (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => v (p i) (j i)) →
      Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => v (p i) (j i+1))) :
    Natural O L x (fun i => v i (f i)) := by
  apply hf.forNat hx (fun i j => bin (v i j)) start _ body
  intro κ p j hj
  have e := (hg.reindex p).below (g:=fun t => v (p t) (j t))
    (fun t => bounded _ _ (hj t))
  simpa only [Small,Sized,bin_len] using e

lemma Unary.binary (h : Unary O L x f) (hx : Sized L x) : Natural O L x f := by
  apply h.forValue hx (fun _ j => j) (Natural.const O hx 0)
    (Small.ofShort h.short) (fun _ _ hj => hj)
  intro κ p j _ w hw _ _ hs
  exact hs.add (Natural.const _ hw 1) hw
end
end BasisSampling.Program.Tape

-- BinaryProduct
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Small.mul (h : Small L f) (k : Small L g) :
    Small L (fun i => f i * g i) := by
  apply Small.ofBits (Short.add h k)
  intro i
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self

lemma Natural.top (h : Natural O L x f) (hx : Sized L x) (hj : Unary O L x g) :
    Gate O L x (fun i => (bin (f i))[g i]?.getD false) :=
  Computes.bitAt h hj hx

lemma Natural.times (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i * g i) := by
  let v := fun i j => high (f i) j * g i
  have e : Natural O L x (fun i => v i (bin (f i)).length) := by
    apply (Computes.length h hx).forValue hx v _ (h.small.mul k.small)
    · intro i j _
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    · intro κ p j hj w hw hi hc hs
      have bit := ((h.reindex p).after hi).top hw hc
      have addend := bit.pickNat hw ((k.reindex p).after hi) (Natural.const _ hw 0)
      apply ((hs.add hs hw).add addend hw).congr
      intro i
      unfold v
      rw [high_step _ _ (hj i),Nat.add_mul,Nat.add_mul]
      split <;> simp
    · simpa only [v,high_zero,zero_mul] using Natural.const O hx 0
  exact e.congr (fun i => by simp [v,high_full])

lemma Natural.pow (h : Natural O L x f) (hx : Sized L x) (k : ℕ) :
    Natural O L x (fun i => f i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Natural.const O hx 1
  | succ k ih => exact (ih.times h hx).congr (fun _ => (pow_succ _ _).symm)
end
end BasisSampling.Program.Tape

-- BinaryDivision
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Natural.prefix (h : Natural O L x f) (hx : Sized L x) (hj : Unary O L x g) :
    Natural O L x (fun i => high (f i) (g i)) := by
  apply Natural.build hx (h.width hx)
    (fun _ => lt_of_le_of_lt (Nat.div_le_self _ _) Nat.lt_log2_self) (fun _ => Nat.succ_pos _)
  intro κ p j _ w hw hi hc
  have hn := (h.reindex p).after hi
  have shift := (hn.width hw).sub ((hj.reindex p).after hi) hw
  apply (hn.bit hw (hc.add shift hw)).cong
  intro i
  exact Nat.testBit_add _ _ _

def larger (a b q : ℕ) := (!(decide (b = 0)) && !(decide (a < (q+q+1)*b)))

lemma digit_quotient (a b m : ℕ) (lo : a+a ≤ m) (hi : m ≤ a+a+1) :
    m / b = if larger m b (a/b) then (a/b+a/b+1) else a/b+a/b := by
  by_cases hb : b = 0
  · simp [hb,larger]
  have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have he := Nat.div_add_mod a b
  rw [Nat.mul_comm b (a/b)] at he
  simp only [larger,hb,decide_false,Bool.not_false,Bool.true_and,Bool.not_eq_true',
    decide_eq_false_iff_not]
  split <;> apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,one_mul] at * <;> omega

lemma Natural.div (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i / g i) := by
  let v := fun i j => high (f i) j / g i
  have e : Natural O L x (fun i => v i (bin (f i)).length) := by
    apply (Computes.length h hx).forValue hx v _ h.small
    · intro i j _
      exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    · intro κ p j hj w hw hi hc hs
      have m := ((h.reindex p).after hi).prefix hw hc.succ
      have b := (k.reindex p).after hi
      have twice := hs.add hs hw
      have hiq := twice.add (Natural.const _ hw 1) hw
      have ok := (b.equal (Natural.const _ hw 0) hw).two (m.less (hiq.times b hw) hw)
        hw (fun a c => (!a && !c))
      apply (ok.pickNat hw hiq twice).congr
      intro i
      unfold v
      exact (digit_quotient (high (f (p i)) (j i)) (g (p i)) (high (f (p i)) (j i + 1))
        (by rw [high_step _ _ (hj i)]; omega)
        (by rw [high_step _ _ (hj i)]; split <;> omega)).symm
    · simpa only [v,high_zero,Nat.zero_div] using Natural.const O hx 0
  exact e.congr (fun i => by simp [v,high_full])

lemma Natural.mod (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i % g i) := by
  apply (h.sub (k.times (h.div k hx) hx) hx).congr
  intro i
  have := Nat.div_add_mod (f i) (g i)
  omega
end
end BasisSampling.Program.Tape

-- GcdSteps
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

namespace Euclid
def step (s : ℕ × ℕ) :=
  if s.2 = 0 then s else (s.2,s.1 % s.2)

lemma step_gcd (s : ℕ × ℕ) : (step s).1.gcd (step s).2 = s.1.gcd s.2 := by
  unfold step
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm s.1,Nat.gcd_rec s.2 s.1,Nat.gcd_comm]

lemma step_le (s : ℕ × ℕ) : max (step s).1 (step s).2 ≤ max s.1 s.2 := by
  unfold step
  split
  · exact le_rfl
  · exact max_le (le_max_right _ _) ((Nat.mod_le _ _).trans (le_max_left _ _))

lemma shrink (s : ℕ × ℕ) : (step (step s)).2*2 ≤ s.2 := by
  rcases s with ⟨a,b⟩
  by_cases hb : b = 0
  · simp [step,hb]
  have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  by_cases hz : a % b = 0
  · simp [step,hb,hz]
  have hu := Nat.mod_lt b (Nat.pos_of_ne_zero hz)
  have hl : b % (a % b) ≤ b - a % b := by
    rw [Nat.mod_eq_sub_mod hr.le]
    exact Nat.mod_le _ _
  simp only [step,hb,hz,if_false]
  omega

def state (s : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | k+1 => step (step (state s k))

lemma bounded (s : ℕ × ℕ) (k : ℕ) :
    max (state s k).1 (state s k).2 ≤ max s.1 s.2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (step_le _).trans ((step_le _).trans ih)

lemma invariant (s : ℕ × ℕ) (k : ℕ) : (state s k).1.gcd (state s k).2 = s.1.gcd s.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,step_gcd,step_gcd,ih]

lemma size (s : ℕ × ℕ) (k : ℕ) : (state s k).2 * 2^k ≤ s.2 := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state,pow_succ',←mul_assoc]
    exact (Nat.mul_le_mul_right _ (shrink _)).trans ih

lemma finish (s : ℕ × ℕ) : (state s (s.2.log2+1)).1 = s.1.gcd s.2 := by
  have he : (state s (s.2.log2+1)).2 = 0 := by
    by_contra h
    have e := (Nat.mul_le_mul_right (2^(s.2.log2+1)) (Nat.pos_of_ne_zero h)).trans
      (size s (s.2.log2+1))
    change 1 * 2^(s.2.log2+1) ≤ s.2 at e
    rw [one_mul] at e
    exact (not_le_of_gt Nat.lt_log2_self) e
  have hh := invariant s (s.2.log2+1)
  rwa [he,Nat.gcd_zero_right] at hh
end Euclid
end
end BasisSampling.Program.Tape

-- GcdProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Small.maximum (h : Small L f) (k : Small L g) :
    Small L (fun i => max (f i) (g i)) := by
  apply Small.ofBits (Short.add h k)
  intro i
  exact max_lt
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

lemma Small.sized (h : Small L f) : Sized L (fun i => bin (f i)) := by
  simpa only [Small,Sized,bin_len] using h

namespace Euclid
variable {s : ι → ℕ × ℕ}

def Pair (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (s : ι → ℕ × ℕ) :=
  Natural O L x (fun i => (s i).1) ∧ Natural O L x (fun i => (s i).2)

def code (s : ℕ × ℕ) := frame (bin s.1) (bin s.2)
lemma Pair.encode (h : Pair O L x s) (hx : Sized L x) :
    Computes O L x (fun i => code (s i)) := Computes.pair h.1 h.2 hx

lemma Pair.decode (h : Computes O L x (fun i => code (s i))) : Pair O L x s :=
  ⟨h.left,h.right⟩

lemma Pair.pass (h : Pair O L x s) (hx : Sized L x) :
    Pair O L x (fun i => step (s i)) := by
  have hh := h.2.equal (Natural.const O hx 0) hx
  constructor
  · apply (hh.pickNat hx h.1 h.2).congr
    intro i; simp [step,apply_ite Prod.fst]
  · apply (hh.pickNat hx h.2 (h.1.mod h.2 hx)).congr
    intro i; simp [step,apply_ite Prod.snd]

lemma Pair.run (h : Pair O L x s) (hx : Sized L x) :
    Pair O L x (fun i => state (s i) ((s i).2.log2+1)) := by
  apply Pair.decode
  apply (h.2.width hx).forNat hx (fun i j => code (state (s i) j)) (h.encode hx)
  · intro κ p j _
    have ht := (h.1.small.maximum h.2.small).reindex p
    have hu := fun t => bounded (s (p t)) (j t)
    exact sized_frame (ht.below (fun t => (le_max_left _ _).trans (hu t))).sized
      (ht.below (fun t => (le_max_right _ _).trans (hu t))).sized
  · intro κ p j _ w hw _ _ hs
    exact (((Pair.decode hs).pass hw).pass hw).encode hw

end Euclid

lemma Natural.gcd (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => (f i).gcd (g i)) := by
  have p : Euclid.Pair O L x (fun i => (f i,g i)) := ⟨h,k⟩
  exact (p.run hx).1.congr (fun _ => Euclid.finish _)

end
end BasisSampling.Program.Tape

-- SignedBinary
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Signed (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (a : ι → ℤ) :=
  Gate O L x (fun i => decide (a i < 0)) ∧ Natural O L x (fun i => (a i).natAbs)
variable {a b : ι → ℤ}

lemma Natural.cast (h : Natural O L x f) (hx : Sized L x) :
    Signed O L x (fun i => (f i : ℤ)) := by
  refine ⟨?_,h⟩
  apply (Computes.constant O hx [false]).congr
  intro i; simp

lemma Natural.diff (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Signed O L x (fun i => (f i : ℤ) - (g i : ℤ)) := by
  refine ⟨(h.less k hx).cong ?_,((h.sub k hx).add (k.sub h hx) hx).congr ?_⟩
  · intro i; simp [sub_neg]
  · intro i; dsimp only; omega

lemma Gate.pickInt {p : ι → Bool} (h : Gate O L x p) (hx : Sized L x)
    (u : Signed O L x a) (v : Signed O L x b) :
    Signed O L x (fun i => if p i then a i else b i) := by
  constructor
  · apply (h.choose hx u.1 v.1).cong
    intro i; cases e : p i <;> simp [e]
  · apply (h.pickNat hx u.2 v.2).congr
    intro i; cases e : p i <;> simp [e]

namespace Signed

lemma congr (h : Signed O L x a) (he : ∀ i, a i = b i) : Signed O L x b :=
  (funext he : a = b) ▸ h

lemma constant (O : ι → Oracle) (hx : Sized L x) (c : ℤ) :
    Signed O L x (fun _ => c) :=
  ⟨Computes.constant O hx [decide (c < 0)],Natural.const _ hx _⟩

lemma pos (h : Signed O L x a) (hx : Sized L x) :
    Natural O L x (fun i => (a i).toNat) := by
  apply (h.1.pickNat hx (Natural.const O hx 0) h.2).congr
  intro i; simp only [decide_eq_true_eq]; split <;> omega

lemma negPart (h : Signed O L x a) (hx : Sized L x) :
    Natural O L x (fun i => (-a i).toNat) := by
  apply (h.1.pickNat hx h.2 (Natural.const O hx 0)).congr
  intro i; simp only [decide_eq_true_eq]; split <;> omega

lemma neg (h : Signed O L x a) (hx : Sized L x) : Signed O L x (fun i => -a i) :=
  ((h.negPart hx).diff (h.pos hx) hx).congr (fun _ => by omega)

lemma add (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i + b i) :=
  (((h.pos hx).add (k.pos hx) hx).diff ((h.negPart hx).add (k.negPart hx) hx) hx).congr
    (fun _ => by omega)

lemma sub (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i - b i) :=
  (h.add (k.neg hx) hx).congr (fun _ => (sub_eq_add_neg _ _).symm)

lemma mul (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i * b i) := by
  refine ⟨?_, (h.2.times k.2 hx).congr (fun _ => (Int.natAbs_mul _ _).symm)⟩
  have ha := (Natural.const O hx 0).less (h.pos hx) hx
  have hb := (Natural.const O hx 0).less (k.pos hx) hx
  apply ((ha.two k.1 hx (· && ·)).two (h.1.two hb hx (· && ·)) hx (· || ·)).cong
  intro i
  simp [mul_neg_iff]

lemma less (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Gate O L x (fun i => decide (a i < b i)) :=
  (h.sub k hx).1.cong (fun i => by simp [sub_neg])

end Signed
end
end BasisSampling.Program.Tape

-- SignedDivision
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
variable {a b : ι → ℤ}

lemma signed_quotient (z : ℤ) (d : ℕ) :
    z / (d : ℤ) = if d = 0 then 0 else if z < 0 then
      -((↑((z.natAbs - 1) / d + 1) : ℤ)) else (↑(z.natAbs/d) : ℤ) := by
  cases d with
  | zero => simp
  | succ d =>
    cases z with
    | ofNat n => simp [Int.natCast_ediv]
    | negSucc n =>
      rw [Int.negSucc_ediv_ofNat_succ]
      rw [if_neg (Nat.succ_ne_zero d),if_pos (show Int.negSucc n < 0 by omega),
        show (Int.negSucc n).natAbs = n+1 from rfl, Nat.add_sub_cancel, Int.negSucc_eq]
      simp

namespace Signed

lemma edivNat (h : Signed O L x a) (k : Natural O L x g) (hx : Sized L x) :
    Signed O L x (fun i => (a i) / (g i : ℤ)) := by
  have one := Natural.const O hx 1
  have z := k.equal (Natural.const O hx 0) hx
  have n := ((((h.2.sub one hx).div k hx).add one hx).cast hx).neg hx
  have e := h.1.pickInt hx n ((h.2.div k hx).cast hx)
  apply (z.pickInt hx (.constant _ hx 0) e).congr
  intro i
  simp only [decide_eq_true_eq,signed_quotient]

lemma ediv (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i / b i) := by
  have e := h.edivNat k.2 hx
  apply (k.1.pickInt hx (e.neg hx) e).congr
  intro i
  simp only [decide_eq_true_eq]
  split
  · rw [show ((b i).natAbs : ℤ) = -b i by omega, Int.ediv_neg,neg_neg]
  · rw [show ((b i).natAbs : ℤ) = b i by omega]

lemma sign (h : Signed O L x a) (hx : Sized L x) :
    Signed O L x (fun i => (a i).sign) := by
  have e := h.2.equal (Natural.const O hx 0) hx
  apply (h.1.pickInt hx (.constant _ hx (-1))
    (e.pickInt hx (.constant _ hx 0) (.constant _ hx 1))).congr
  intro i
  simp only [decide_eq_true_eq]
  split
  · exact (Int.sign_eq_neg_one_of_neg (by omega)).symm
  split
  · rw [show a i = 0 by omega]; rfl
  · exact (Int.sign_eq_one_of_pos (by omega)).symm

end Signed
end
end BasisSampling.Program.Tape

-- FractionProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Fraction (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (a : ι → ℚ) :=
  Signed O L x (fun i => (a i).num) ∧ Natural O L x (fun i => (a i).den)

lemma Signed.rat {v : ι → ℤ} (h : Signed O L x v) (hx : Sized L x) :
    Fraction O L x (fun i => (v i : ℚ)) :=
  ⟨h.congr (fun _ => (Rat.num_intCast _).symm),
    (Natural.const O hx 1).congr (fun _ => (Rat.den_intCast _).symm)⟩

lemma Computes.entry {s : ι → Instance} (h : Computes O L x (fun i => (s i).input))
    (hx : Sized L x) (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Fraction O L x (fun i => (s i).p (j i)) := by
  have hh : Computes O L x (fun i => (s i).input ++ []) :=
    h.congr (fun _ => (List.append_nil _).symm)
  obtain ⟨sa,na,da⟩ := hh.coordinate hx j hj
  exact ⟨⟨sa,na⟩,da⟩

namespace Fraction
variable {a b : ι → ℚ}

lemma congr (h : Fraction O L x a) (he : ∀ i, a i = b i) : Fraction O L x b :=
  (funext he : a = b) ▸ h

lemma constant (O : ι → Oracle) (hx : Sized L x) (q : ℚ) :
    Fraction O L x (fun _ => q) :=
  ⟨.constant O hx q.num,.const O hx q.den⟩

lemma neg (h : Fraction O L x a) (hx : Sized L x) :
    Fraction O L x (fun i => -a i) := by
  refine ⟨(h.1.neg hx).congr ?_,h.2.congr ?_⟩ <;> intro i <;> simp

lemma add (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i + b i) := by
  have m := (h.1.mul (k.2.cast hx) hx).add (k.1.mul (h.2.cast hx) hx) hx
  have d := h.2.times k.2 hx
  have g := m.2.gcd d hx
  exact ⟨(m.edivNat g hx).congr (fun _ => (Rat.num_add _ _).symm),
    (d.div g hx).congr (fun _ => (Rat.den_add _ _).symm)⟩

lemma sub (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i - b i) :=
  (h.add (k.neg hx) hx).congr (fun _ => (sub_eq_add_neg _ _).symm)

lemma mul (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i * b i) := by
  have m := h.1.mul k.1 hx
  have d := h.2.times k.2 hx
  have g := m.2.gcd d hx
  exact ⟨(m.edivNat g hx).congr (fun _ => (Rat.num_mul _ _).symm),
    (d.div g hx).congr (fun _ => (Rat.den_mul _ _).symm)⟩

lemma inv (h : Fraction O L x a) (hx : Sized L x) :
    Fraction O L x (fun i => (a i)⁻¹) := by
  have e := h.1.2.equal (Natural.const O hx 0) hx
  refine ⟨((h.1.sign hx).mul (h.2.cast hx) hx).congr (fun _ => (Rat.num_inv _).symm),?_⟩
  apply (e.pickNat hx (Natural.const O hx 1) h.1.2).congr
  intro i; simp [Rat.den_inv]

lemma div (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i / b i) :=
  (h.mul (k.inv hx) hx).congr (fun _ => (Rat.div_def _ _).symm)

lemma less (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Gate O L x (fun i => decide (a i < b i)) := by
  apply ((h.1.mul (k.2.cast hx) hx).less (k.1.mul (h.2.cast hx) hx) hx).cong
  intro i
  simp only [Rat.lt_iff]

end Fraction
end
end BasisSampling.Program.Tape

-- FieldList
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def rows (l : List Bits) : Bits := l.foldr frame []
lemma rows_nil : rows [] = [] := rfl
lemma rows_cons (u : Bits) (l : List Bits) : rows (u::l) = frame u (rows l) := rfl

lemma rows_length (l : List Bits) (m : ℕ) (h : ∀ u ∈ l, u.length ≤ m) :
    (rows l).length ≤ l.length * (2*m+1) := by
  induction l with
  | nil => simp [rows_nil]
  | cons u l ih =>
    rw [rows_cons,frame_length,List.length_cons,Nat.succ_mul l.length]
    have hu := h u List.mem_cons_self
    have hl := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    omega

lemma rows_drop (l : List Bits) (j : ℕ) :
    (rows (l.drop j)).length ≤ (rows l).length := by
  induction l generalizing j with
  | nil => simp
  | cons u l ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons,rows_cons,frame_length]
      exact (ih j).trans (Nat.le_add_left _ _)

lemma rows_open (l : List Bits) (j : ℕ) (hj : j < l.length) :
    rows (l.drop j) = frame l[j] (rows (l.drop (j+1))) := by
  rw [List.drop_eq_getElem_cons hj,rows_cons]

def lastRows (l : List Bits) (j : ℕ) := rows (l.drop (l.length-j))

lemma lastRows_next (l : List Bits) (j : ℕ) (hj : j < l.length) :
    lastRows l (j+1) =
      frame (l[l.length-(j+1)]'(by omega)) (lastRows l j) := by
  unfold lastRows
  rw [rows_open l _ (by omega),show l.length-(j+1)+1=l.length-j by omega]

lemma bounded_rows {l : ι → List Bits} (hn : Short L (fun i => (l i).length))
    (h : Sized (fun t : Σ i, Fin (l i).length => L t.1)
      (fun t => (l t.1)[t.2.val])) : Sized L (fun i => rows (l i)) := by
  obtain ⟨a,b,t⟩ := h
  have hh := (Short.const L a).mul (((Short.arg L).add (.const L 1)).pow b)
  apply (hn.mul (((Short.const L 2).mul hh).add (.const L 1))).below
  intro i
  apply rows_length
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
  exact t ⟨i,⟨j,hj⟩⟩

end
end BasisSampling.Program.Tape

-- FieldProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare
variable {l : ι → List Bits}

def Fields (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (l : ι → List Bits) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (l (p t)).length) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => (l (p i))[j i])

lemma Fields.size (h : Fields O L x l) (hx : Sized L x)
    (hn : Short L (fun i => (l i).length)) :
    Sized L (fun i => rows (l i)) := by
  let p : (Σ i, Fin (l i).length) → ι := Sigma.fst
  let j := fun t : Σ i, Fin (l i).length => t.2.val
  have hj : Short (fun t => L (p t)) j := (hn.reindex p).below (fun t => t.2.isLt.le)
  have hw := sized_frame (Short.reindex hx p) (marks_size hj)
  have hh := Computes.refl (fun t => O (p t)) hw
  exact bounded_rows hn (h p (fun t => t.2) hw hh.left hh.right).size

lemma Fields.make (h : Fields O L x l) (hx : Sized L x)
    (hn : Unary O L x (fun i => (l i).length)) :
    Computes O L x (fun i => rows (l i)) := by
  have hh := h.size hx hn.short
  have e : Computes O L x (fun i => lastRows (l i) (l i).length) := by
    apply hn.forNat hx (fun i j => lastRows (l i) j)
    · apply (Computes.constant O hx []).congr
      intro i; simp [lastRows,rows_nil]
    · intro κ p j _
      exact (Short.reindex hh p).below (fun t => rows_drop _ _)
    · intro κ p j hj w hw hi hc hs
      let a := fun t => (⟨(l (p t)).length-(j t+1),by have := hj t; omega⟩ :
        Fin (l (p t)).length)
      have hd := ((hn.reindex p).after hi).sub hc.succ hw
      apply ((h p a hw hi hd).pair hs hw).congr
      intro t; exact (lastRows_next _ _ (hj t)).symm
  exact e.congr (fun _ => by simp [lastRows])

lemma Computes.nth (h : Computes O L x (fun i => rows (l i))) (hx : Sized L x)
    (j : ∀ i, Fin (l i).length) (hj : Unary O L x (fun i => (j i).val)) :
    Computes O L x (fun i => (l i)[j i]) := by
  have e : Computes O L x (fun i => rows ((l i).drop (j i).val)) := by
    apply hj.forNat hx (fun i r => rows ((l i).drop r))
    · simpa only [List.drop_zero] using h
    · intro κ p r _
      exact (Short.reindex h.size p).below (fun t => rows_drop _ _)
    · intro κ p r hr w hw hi hc hs
      exact (hs.congr (fun t => rows_open _ _ ((hr t).trans (j (p t)).isLt))).right
  exact (e.congr (fun i => rows_open _ _ (j i).isLt)).left
end
end BasisSampling.Program.Tape

-- IndexedFields
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def tab {n : ℕ} (a : Fin n → Bits) := rows (List.ofFn a)

def Table (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {f : ι → ℕ}
    (a : (i : ι) → Fin (f i) → Bits) :=
  Computes O L x (fun i => tab (a i))

namespace Table
variable {a : (i : ι) → Fin (f i) → Bits}

lemma read (h : Table O L x a) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Computes O L x (fun i => a i (j i)) := by
  let k := fun i => (⟨(j i).val,by simp⟩ : Fin (List.ofFn (a i)).length)
  apply (Computes.nth (l:=fun i => List.ofFn (a i)) h hx k hj).congr
  intro i; simp [k]

lemma make (hx : Sized L x) (hn : Unary O L x f)
    (field : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Table O L x a := by
  apply Fields.make (l:=fun i => List.ofFn (a i)) _ hx (hn.congr (by simp))
  intro κ p j w hw hi hc
  let k := fun t => (⟨(j t).val,by simpa using (j t).isLt⟩ : Fin (f (p t)))
  apply (field p k hw hi hc).congr
  intro i; simp [k]

lemma size (h : Table O L x a) : Sized L (fun i => tab (a i)) := Computes.size h

lemma pull (h : Table O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Table (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  hi.seq (Computes.reindex h p)

end Table
end
end BasisSampling.Program.Tape

-- FieldValues
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def intWord (a : ℤ) := decide (a < 0) :: bin a.natAbs
def ratWord (a : ℚ) := frame (intWord a.num) (bin a.den)

variable {a : ι → ℤ} {b : ι → ℚ}

lemma Signed.word (h : Signed O L x a) (hx : Sized L x) :
    Computes O L x (fun i => intWord (a i)) := Computes.push h.1 hx h.2

lemma Computes.integer (h : Computes O L x (fun i => intWord (a i))) :
    Signed O L x a := ⟨h.head,h.uncons⟩

lemma Fraction.word (h : Fraction O L x b) (hx : Sized L x) :
    Computes O L x (fun i => ratWord (b i)) := (h.1.word hx).pair h.2 hx

lemma Computes.fraction (h : Computes O L x (fun i => ratWord (b i))) :
    Fraction O L x b := ⟨h.left.integer,h.right⟩

lemma int_size (h : Small L (fun i => (a i).natAbs)) :
    Sized L (fun i => intWord (a i)) := Short.add h.sized (.const _ 1)

lemma rat_size (hn : Small L (fun i => (b i).num.natAbs))
    (hd : Small L (fun i => (b i).den)) : Sized L (fun i => ratWord (b i)) :=
  sized_frame (int_size hn) hd.sized

lemma Signed.pull (h : Signed O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  ⟨hi.seq (Computes.reindex h.1 p), (h.2.reindex p).after hi⟩

lemma Fraction.pull (h : Fraction O L x b) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => b (p i)) :=
  ⟨h.1.pull p hi,(h.2.reindex p).after hi⟩
end
end BasisSampling.Program.Tape

-- IntegerSum
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def intPrefix {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :=
  ∑ t : Fin n, if t.val < j then a t else 0

lemma int_step {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    intPrefix a (j+1) = intPrefix a j + a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 0) =
      (if t.val < j then a t else 0) + (if t = k then a t else 0) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [intPrefix,he,sum_add_distrib]
  simp [k]

lemma int_bounded {n b : ℕ} (a : Fin n → ℤ) (h : ∀ i, (a i).natAbs ≤ b)
    (j : ℕ) (hj : j ≤ n) : (intPrefix a j).natAbs ≤ j * b := by
  induction j with
  | zero => simp [intPrefix]
  | succ j ih =>
    rw [int_step a j hj,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih (by omega)) (h _))

lemma Small.twoPow (h : Short L f) : Small L (fun i => 2^(f i)) :=
  Small.ofBits (h.add (.const L 1)) (fun _ => Nat.pow_lt_pow_right (by decide) (by omega))

variable {a : ∀ i, Fin (f i) → ℤ}

lemma Table.intBound (h : Table O L x (fun i j => intWord (a i j))) :
    ∃ B, Short L B ∧ ∀ i j, (a i j).natAbs ≤ 2^(B i) := by
  refine ⟨_,h.size,?_⟩
  intro i j
  have hh : intWord (a i j) ∈ List.ofFn (fun t => intWord (a i t)) :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  have le (u : Bits) (l : List Bits) (hu : u ∈ l) : u.length ≤ (rows l).length := by
    induction l with
    | nil => simp at hu
    | cons v l ih =>
      rw [rows_cons,frame_length]
      rcases List.mem_cons.mp hu with rfl|e
      · omega
      · exact (ih e).trans (Nat.le_add_left _ _)
  have he := le _ _ hh
  rw [intWord,List.length_cons,bin_len] at he
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans he))

lemma Table.sumInt (h : Table O L x (fun i j => intWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => ∑ j, a i j) := by
  obtain ⟨B,hB,hu⟩ := h.intBound
  have hs := (Small.ofShort hn.short).mul (Small.twoPow hB)
  have hh : Computes O L x (fun i => intWord (intPrefix (a i) (f i))) := by
    apply hn.forNat hx (fun i j => intWord (intPrefix (a i) j))
    · apply (Computes.constant O hx (intWord 0)).congr
      intro i; simp [intPrefix]
    · intro κ p j hj
      apply int_size
      exact (hs.reindex p).below (fun t => (int_bounded _ (hu _) _ (hj t)).trans
        (Nat.mul_le_mul_right _ (hj t)))
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).integer
      apply ((hp.integer.add hv hw).word hw).congr
      intro t; rw [int_step _ _ (hj t)]
  exact hh.integer.congr (fun i => by simp [intPrefix])

end
end BasisSampling.Program.Tape

-- MaskWord
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Unary.equal (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Gate O L x (fun i => decide (f i = g i)) := (h.binary hx).equal (k.binary hx) hx

theorem Unary.vector (hf : Unary O L x f) (hx : Sized L x)
    (a : ∀ i, Fin (f i) → Bool)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Computes O L x (fun i => List.ofFn (a i)) := by
  have he : Computes O L x (fun i => (List.ofFn (a i)).take (f i)) := by
    apply hf.forNat hx (fun i j => (List.ofFn (a i)).take j)
    · simpa only [List.take_zero] using Computes.constant O hx []
    · intro κ p j _
      exact (hf.short.reindex p).below (fun t => by simp)
    · intro κ p j hj w hw hi hc hs
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      apply (hs.append (read p k hw hi hc) hw).congr
      intro i
      rw [List.take_succ_eq_append_getElem (by simpa using hj i),List.getElem_ofFn]
  exact he.congr (fun i => List.take_of_length_le (by simp))

def Mask (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (S : ∀ i, Subsets (f i)) := Computes O L x (fun i => setBits (S i))

namespace Mask
variable {S : ∀ i, Subsets (f i)}

lemma mem (h : Mask O L x S) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (j i ∈ S i)) := by
  apply (Computes.bitAt h hj hx).congr
  intro i; simp [setBits]

lemma dimension (h : Mask O L x S) (hx : Sized L x) :
    Unary O L x f := (Computes.length h hx).congr (by simp [setBits])

lemma pull (h : Mask O L x S) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Mask (fun i => O (p i)) (fun i => L (p i)) w (fun i => S (p i)) :=
  hi.seq (Computes.reindex h p)

lemma empty (hf : Unary O L x f) (hx : Sized L x) :
    Mask O L x (fun i => (∅ : Subsets (f i))) := by
  apply hf.vector hx (fun i j => decide (j ∈ (∅ : Subsets (f i))))
  intro κ p j w hw hi hc
  apply (Computes.constant _ hw [false]).congr
  intro i; simp

lemma put (h : Mask O L x S) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Mask O L x (fun i => insert (j i) (S i)) := by
  apply (h.dimension hx).vector hx (fun i k => decide (k ∈ insert (j i) (S i)))
  intro κ p k w hw hi hc
  have eq := hc.equal ((hj.reindex p).after hi) hw
  have mb := (h.pull p hi).mem hw k hc
  apply (eq.two mb hw (· || ·)).cong
  intro i; simp [Fin.val_inj]
end Mask
end
end BasisSampling.Program.Tape

-- RankProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize

def observed (D : Oracle) {n : ℕ} (S : Subsets n) : Bool := D (setBits S)

def scanned (D : Oracle) {n : ℕ} (S : Subsets n) (j : ℕ) :=
  extendList (observed D) S ((List.finRange n).drop (n-j))

lemma scan_next (D : Oracle) {n : ℕ} (S : Subsets n) (j : ℕ) (hj : j < n) :
    let k : Fin n := ⟨n-(j+1),by omega⟩
    let A := scanned D S j
    let T := insert k A
    scanned D S (j+1) = if k ∈ S ∧ D (setBits T) = true then T else A := by
  dsimp only [scanned]
  rw [List.drop_eq_getElem_cons (show n-(j+1) < (List.finRange n).length by
    rw [List.length_finRange]; omega),show n-(j+1)+1 = n-j by omega,
    List.getElem_finRange,extendList]
  rfl

namespace Mask
variable {S : ∀ i, Subsets (f i)}

lemma count (h : Mask O L x S) (hx : Sized L x) :
    Signed O L x (fun i => ((S i).card : ℤ)) := by
  let a := fun i j => if j ∈ S i then (1:ℤ) else 0
  have t : Table O L x (fun i j => intWord (a i j)) := by
    apply Table.make hx (h.dimension hx)
    intro κ p j w hw hi hc
    have mb := (h.pull p hi).mem hw j hc
    apply ((mb.pickInt hw (Signed.constant _ hw 1) (Signed.constant _ hw 0)).word hw).congr
    intro i; simp [a]
  apply (t.sumInt hx (h.dimension hx)).congr
  intro i
  simp [a,sum_ite_mem]

lemma scan (h : Mask O L x S) (hx : Sized L x) :
    Mask O L x (fun i => extendList (observed (O i)) (S i) (List.finRange (f i))) := by
  have hn := h.dimension hx
  have e : Mask O L x (fun i => scanned (O i) (S i) (f i)) := by
    apply hn.forNat hx (fun i j => setBits (scanned (O i) (S i) j))
    · apply (Computes.congr (Mask.empty hn hx))
      intro i
      unfold scanned
      rw [Nat.sub_zero,List.drop_eq_nil_of_le (by simp),extendList]
    · intro κ p j _
      simpa only [Sized,setBits,List.length_ofFn] using hn.short.reindex p
    · intro κ p j hj w hw hi hc hs
      let k := fun t => (⟨f (p t)-(j t+1),by have := hj t; omega⟩ : Fin (f (p t)))
      have hk := ((hn.reindex p).after hi).sub hc.succ hw
      have ha : Mask (fun t => O (p t)) (fun t => L (p t)) w
          (fun t => scanned (O (p t)) (S (p t)) (j t)) := hs
      have en := ha.put hw k hk
      have mb := (h.pull p hi).mem hw k hk
      have yes := mb.two (Computes.ask en) hw (· && ·)
      apply (Computes.choose yes hw en hs).congr
      intro i
      rw [scan_next _ _ _ (hj i)]
      simp only [Bool.and_eq_true,decide_eq_true_eq,k]
      split <;> rfl
  apply Computes.congr e
  intro i; simp [scanned]

lemma rank (h : Mask O L x S) (hx : Sized L x) :
    Signed O L x (fun i => (rankQuery (observed (O i)) (S i) : ℤ)) :=
  (h.scan hx).count hx
end Mask
end
end BasisSampling.Program.Tape

-- CommonDenominator
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize

def partialDen (s : Instance) (j : ℕ) :=
  ∏ t : Fin s.n, if t.val < j then (s.p t).den else 1

lemma den_step (s : Instance) (j : ℕ) (hj : j < s.n) :
    partialDen s (j+1) = partialDen s j * (s.p ⟨j,hj⟩).den := by
  let k : Fin s.n := ⟨j,hj⟩
  have he (t : Fin s.n) : (if t.val < j+1 then (s.p t).den else 1) =
      (if t.val < j then (s.p t).den else 1) * (if t = k then (s.p t).den else 1) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [partialDen,he,prod_mul_distrib]
  simp [k]

lemma den_bound (s : Instance) (j : ℕ) : partialDen s j ≤ denom s.p := by
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro t _
  split
  · exact le_rfl
  · exact (s.p t).den_pos

variable {s : ι → Instance}

lemma Computes.dim (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => (s i).n) := by
  have hh : Computes O L x (fun i => (s i).input ++ []) :=
    h.congr (fun _ => (List.append_nil _).symm)
  exact (hh.ground hx).1

lemma Computes.common (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Natural O L x (fun i => denom (s i).p) := by
  have hs : Small L (fun i => denom (s i).p) :=
    (Small.twoPow h.size).below (fun i => denom_le _)
  have he : Natural O L x (fun i => partialDen (s i) (s i).n) := by
    apply (h.dim hx).forValue hx (fun i => partialDen (s i)) _ hs (fun i j _ => den_bound _ _)
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (s (p t)).n)
      have hd := ((hi.seq (h.reindex p)).entry hw k hc).2
      exact (hp.times hd hw).congr (fun i => (den_step _ _ (hj i)).symm)
    · apply (Natural.const O hx 1).congr
      intro i; simp [partialDen]
  exact he.congr (fun i => by simp [partialDen,denom])

lemma Computes.scaledEntry (h : Computes O L x (fun i => (s i).input))
    (hx : Sized L x) (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => scaled (s i).p (j i)) := by
  have he := h.entry hx j hj
  exact (((h.common hx).div he.2 hx).cast hx).mul he.1 hx

end
end BasisSampling.Program.Tape

-- SlackProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize
variable {s : ι → Instance} {S : ∀ i, Subsets (s i).n}

lemma Computes.mass (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Mask O L x S) :
    Signed O L x (fun i => ∑ j ∈ S i, scaled (s i).p j) := by
  let a := fun i j => if j ∈ S i then scaled (s i).p j else 0
  have t : Table O L x (fun i j => intWord (a i j)) := by
    apply Table.make hx (h.dim hx)
    intro κ p j w hw hi hc
    have mb := (hs.pull p hi).mem hw j hc
    have val := (hi.seq (h.reindex p)).scaledEntry hw j hc
    apply ((mb.pickInt hw val (Signed.constant _ hw 0)).word hw).congr
    intro i; simp [a]
  apply (t.sumInt hx (h.dim hx)).congr
  intro i; simp [a,sum_ite_mem]

lemma Computes.slack (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Mask O L x S) :
    Signed O L x (fun i => slackZ (observed (O i)) (s i).p (S i)) :=
  (((h.common hx).cast hx).mul (hs.rank hx) hx).sub (h.mass hx hs) hx

lemma Computes.force (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Mask O L x S) (j k : ∀ i, Fin (s i).n)
    (hj : Unary O L x (fun i => (j i).val)) (hk : Unary O L x (fun i => (k i).val)) :
    Signed O L x (fun i => forceZ (observed (O i)) (s i).p (j i) (k i) (S i)) := by
  have zero := Signed.constant O hx 0
  have one := Signed.constant O hx 1
  have a := (hs.mem hx j hj).pickInt hx zero one
  have b := (hs.mem hx k hk).pickInt hx one zero
  have e := ((h.common hx).cast hx).mul (a.add b hx) hx
  apply ((h.slack hx hs).add e hx).congr
  intro i; simp only [forceZ,decide_eq_true_eq]

end
end BasisSampling.Program.Tape

-- SortPosition
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Mask.cardinal {S : ∀ i, Subsets (f i)} (h : Mask O L x S) (hx : Sized L x) :
    Unary O L x (fun i => (S i).card) := by
  have ha : Natural O L x (fun i => (S i).card) := (h.count hx).2
  exact Computes.smallNat ha hx ((h.dimension hx).short.below
    (fun i => by simpa using (S i).card_le_univ))

lemma card_position {n : ℕ} (σ : Order n) (i : Fin n) :
    (pre σ (σ i).val).card = (σ i).val := by
  have e : (pre σ (σ i).val).image σ = Iio (σ i) := by
    ext j
    rw [mem_image,mem_Iio]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact mem_pre.mp hk
    · intro hj
      exact ⟨σ.symm j,mem_pre.mpr (by rw [Equiv.apply_symm_apply]; exact hj),
        σ.apply_symm_apply j⟩
  rw [←card_image_of_injective _ σ.injective,e,Fin.card_Iio]

lemma earlier {n : ℕ} {α : Type} [LinearOrder α] (a : Fin n → α) (j k : Fin n) :
    (Tuple.sort a).symm j < (Tuple.sort a).symm k ↔
      a j < a k ∨ (a j = a k ∧ j < k) := by
  have hh := (Tuple.eq_sort_iff (f:=a) (σ:=Tuple.sort a)).mp rfl
  have hs : ∀ u v, (Tuple.sort a).symm u < (Tuple.sort a).symm v →
      a u < a v ∨ (a u = a v ∧ u < v) := by
    intro u v hu
    have le : a u ≤ a v := by simpa using hh.1 hu.le
    rcases le.eq_or_lt with h|h
    · exact Or.inr ⟨h,by simpa using hh.2 _ _ hu (by simpa using h)⟩
    exact Or.inl h
  refine ⟨hs j k,fun h => ?_⟩
  by_contra ht
  rcases (le_of_not_gt ht).eq_or_lt with e|e
  · have := (Tuple.sort a).symm.injective e
    subst k; simp at h
  rcases hs _ _ e with e|⟨he,hk⟩
  · exact (not_lt_of_ge (h.elim (fun t => t.le) (fun t => t.1.le))) e
  · rw [he] at h
    exact (not_lt_of_ge hk.le) (by simpa using h)

def Positions (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (σ : ∀ i, Order (f i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (σ (p i) (j i)).val)

end
end BasisSampling.Program.Tape

-- SortProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Comparable (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} {α : ι → Type} [∀ i, LinearOrder (α i)] (a : ∀ i, Fin (f i) → α i) :=
  ∀ {κ : Type} (p : κ → ι) (j k : ∀ t, Fin (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (k i).val) →
    Gate (fun i => O (p i)) (fun i => L (p i)) w
      (fun i => decide (a (p i) (j i) < a (p i) (k i)))

lemma Comparable.sort {α : ι → Type} [∀ i, LinearOrder (α i)]
    {a : ∀ i, Fin (f i) → α i} (h : Comparable O L x a) (hn : Unary O L x f) :
    Positions O L x (fun i => (Tuple.sort (a i)).symm) := by
  intro κ p j w hw hi hc
  let σ := fun t => (Tuple.sort (a (p t))).symm
  let S := fun t => pre (σ t) ((σ t) (j t)).val
  have mask : Mask (fun t => O (p t)) (fun t => L (p t)) w S := by
    apply ((hn.reindex p).after hi).vector hw (fun t k => decide (k ∈ S t))
    intro μ q k v hv hu hd
    have hj := (hc.reindex q).after hu
    have he := hu.seq (hi.reindex q)
    have lt := h (p ∘ q) k (fun t => j (q t)) hv he hd hj
    have gt := h (p ∘ q) (fun t => j (q t)) k hv he hj hd
    have idx : Gate (fun t => O (p (q t))) (fun t => L (p (q t))) v
        (fun i => decide (k i < j (q i))) := hd.lt hj hv
    apply (lt.three gt idx hv (fun l g t => l || (!g && t))).cong
    intro i
    simp only [S,σ,Function.comp_apply,mem_pre,←Fin.lt_def,earlier]
    by_cases b : a (p (q i)) (k i) < a (p (q i)) (j (q i))
    · simp [b]
    rcases (le_of_not_gt b).eq_or_lt with e|e
    · simp [e]
    simp [b,e,ne_of_gt e]
  exact (mask.cardinal hw).congr (fun _ => card_position _ _)

namespace Positions
variable {σ : ∀ i, Order (f i)}
lemma pull (h : Positions O L x σ) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Positions (fun i => O (p i)) (fun i => L (p i)) w (fun i => σ (p i)) := by
  intro μ q j v hv hu hc
  exact h (p ∘ q) j hv (hu.seq (hi.reindex q)) hc

lemma prefixMask (h : Positions O L x σ) (hx : Sized L x)
    (hn : Unary O L x f) (hg : Unary O L x g) : Mask O L x (fun i => pre (σ i) (g i)) := by
  apply hn.vector hx (fun i j => decide (j ∈ pre (σ i) (g i)))
  intro κ p j w hw hi hc
  apply ((h p j hw hi hc).lt ((hg.reindex p).after hi) hw).congr
  intro i; simp

end Positions
end
end BasisSampling.Program.Tape

-- ValueProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize
def Values (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (a : ∀ i, Subsets (f i) → ℤ) :=
  ∀ {κ : Type} (p : κ → ι) (S : ∀ t, Subsets (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Mask (fun i => O (p i)) (fun i => L (p i)) w S →
    Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (S i))

lemma Computes.forceValues {s : ι → Instance} (h : Computes O L x (fun i => (s i).input))
    (j k : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Values O L x (fun i => forceZ (observed (O i)) (s i).p (j i) (k i)) := by
  intro κ p S w hw hi hs
  exact (hi.seq (h.reindex p)).force hw hs (fun t => j (p t)) (fun t => k (p t))
    ((hj.reindex p).after hi) ((hk.reindex p).after hi)

namespace Values
variable {a : ∀ i, Subsets (f i) → ℤ} {σ : ∀ i, Order (f i)}
    {S T : ∀ i, Subsets (f i)}

lemma pull (h : Values O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Values (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q B v hv hu hb
  exact h (p ∘ q) B hv (hu.seq (hi.reindex q)) hb

lemma eval (h : Values O L x a) (hx : Sized L x) (hs : Mask O L x S) :
    Signed O L x (fun i => a i (S i)) := h id S hx (Computes.refl O hx) hs

lemma best (h : Values O L x a) (hx : Sized L x) (hs : Mask O L x S) (ht : Mask O L x T) :
    Mask O L x (fun i => better (a i) (S i) (T i)) := by
  have cmp := (h.eval hx ht).less (h.eval hx hs) hx
  apply (Computes.choose cmp hx ht hs).congr
  intro i
  simp only [better,decide_eq_true_eq]
  by_cases e : a i (S i) ≤ a i (T i)
  · simp [e,not_lt.mpr e]
  simp [e,lt_of_not_ge e]

lemma search (h : Values O L x a) (hx : Sized L x) (hn : Unary O L x f)
    (ht : Positions O L x σ) : Mask O L x (fun i => scan (a i) (σ i) (f i)) := by
  apply hn.forNat hx (fun i j => setBits (scan (a i) (σ i) j)) (Mask.empty hn hx)
  · intro κ p j _
    simpa only [Sized,setBits,List.length_ofFn] using hn.short.reindex p
  · intro κ p j _ w hw hi hc hs
    have hu := Positions.prefixMask (σ:=fun i => σ (p i)) (ht.pull p hi) hw ((hn.reindex p).after hi) hc.succ
    exact Values.best (a:=fun i => a (p i)) (h.pull p hi) hw hs hu

lemma slope (h : Values O L x a) (hx : Sized L x) (hn : Unary O L x f)
    (ht : Positions O L x σ) (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => gradient (a i) (σ i) (j i)) := by
  have k := ht id j hx (Computes.refl O hx) hj
  exact (h.eval hx (ht.prefixMask hx hn k.succ)).sub
    (h.eval hx (ht.prefixMask hx hn k)) hx

end Values
end
end BasisSampling.Program.Tape

-- IntegerTables
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid

def ivec {n : ℕ} (a : Fin n → ℤ) := tab (fun j => intWord (a j))
def imat {n : ℕ} (A : Mat n) := tab (fun j => ivec (A j))
def Vec (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (a : ∀ i, Fin (f i) → ℤ) :=
  Computes O L x (fun i => ivec (a i))
def Matrices (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (A : ∀ i, Mat (f i)) :=
  Computes O L x (fun i => imat (A i))

variable {a : ∀ i, Fin (f i) → ℤ} {A : ∀ i, Mat (f i)}

lemma Vec.pull (h : Vec O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Vec (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  hi.seq (Computes.reindex h p)

lemma Matrices.pull (h : Matrices O L x A) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Matrices (fun i => O (p i)) (fun i => L (p i)) w (fun i => A (p i)) :=
  hi.seq (Computes.reindex h p)

lemma Vec.get (h : Vec O L x a) (hx : Sized L x) (j : ∀ i, Fin (f i))
    (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => a i (j i)) :=
  (Table.read (a:=fun i j => intWord (a i j)) h hx j hj).integer

lemma Vec.sum (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Signed O L x (fun i => ∑ j, a i j) :=
  Table.sumInt (a:=a) h hx hn

lemma Matrices.row (h : Matrices O L x A) (hx : Sized L x) (j : ∀ i, Fin (f i))
    (hj : Unary O L x (fun i => (j i).val)) : Vec O L x (fun i => A i (j i)) :=
  Table.read (a:=fun i j => ivec (A i j)) h hx j hj

lemma Matrices.get (h : Matrices O L x A) (hx : Sized L x)
    (j k : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Signed O L x (fun i => A i (j i) (k i)) :=
  (h.row hx j hj).get hx k hk

lemma Vec.make (hx : Sized L x) (hn : Unary O L x f)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Vec O L x a := by
  apply Table.make (a:=fun i j => intWord (a i j)) hx hn
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw

lemma Matrices.make (hx : Sized L x) (hn : Unary O L x f)
    (read : ∀ {κ : Type} (p : κ → ι) (j k : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (k i).val) →
      Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => A (p i) (j i) (k i))) :
    Matrices O L x A := by
  apply Table.make (a:=fun i j => ivec (A i j)) hx hn
  intro κ p j w hw hi hc
  apply Vec.make (a:=fun t => A (p t) (j t)) hw ((hn.reindex p).after hi)
  intro μ q k v hv hu hd
  exact read (p ∘ q) (fun t => j (q t)) k hv (hu.seq (hi.reindex q)) ((hc.reindex q).after hu) hd
end
end BasisSampling.Program.Tape

-- DotProduct
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a b : ∀ i, Fin (f i) → ℤ} {A B : ∀ i, Mat (f i)}

lemma Matrices.column (h : Matrices O L x A) (hx : Sized L x) (hn : Unary O L x f)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Vec O L x (fun i k => A i k (j i)) := by
  apply Vec.make hx hn
  intro κ p k w hw hi hc
  exact (h.pull p hi).get hw k (fun t => j (p t)) hc ((hj.reindex p).after hi)

lemma Vec.dot (h : Vec O L x a) (k : Vec O L x b) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => a i ⬝ᵥ b i) := by
  have t : Vec O L x (fun i j => a i j * b i j) := by
    apply Vec.make hx hn
    intro κ p j w hw hi hc
    exact ((h.pull p hi).get hw j hc).mul ((k.pull p hi).get hw j hc) hw
  exact t.sum hx hn

lemma Matrices.mulVec (h : Matrices O L x A) (k : Vec O L x a) (hx : Sized L x)
    (hn : Unary O L x f) : Vec O L x (fun i => A i *ᵥ a i) := by
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  exact ((h.pull p hi).row hw j hc).dot (k.pull p hi) hw ((hn.reindex p).after hi)

lemma Matrices.vecMul (h : Matrices O L x A) (k : Vec O L x a) (hx : Sized L x)
    (hn : Unary O L x f) : Vec O L x (fun i => a i ᵥ* A i) := by
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  have n := (hn.reindex p).after hi
  exact (k.pull p hi).dot ((h.pull p hi).column hw n j hc) hw n

lemma Matrices.mul (h : Matrices O L x A) (k : Matrices O L x B) (hx : Sized L x)
    (hn : Unary O L x f) : Matrices O L x (fun i => A i * B i) := by
  apply Matrices.make hx hn
  intro κ p j l w hw hi hc hd
  have n := (hn.reindex p).after hi
  exact ((h.pull p hi).row hw j hc).dot ((k.pull p hi).column hw n l hd) hw n

lemma Matrices.unit (O : ι → Oracle) (hx : Sized L x) (hn : Unary O L x f) :
    Matrices O L x (fun i => (1 : Mat (f i))) := by
  apply Matrices.make hx hn
  intro κ p j l w hw hi hc hd
  apply ((hc.equal hd hw).pickInt hw (Signed.constant _ hw 1) (Signed.constant _ hw 0)).congr
  intro t; simp [Matrix.one_apply,Fin.val_inj]
end
end BasisSampling.Program.Tape

-- MaxCoordinate
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid

def firstMax {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :=
  (univ.filter (fun t : Fin n => t.val < j)).sup (fun t => (a t).natAbs)

lemma max_step {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    firstMax a (j+1) = max (a ⟨j,hj⟩).natAbs (firstMax a j) := by
  let k := (⟨j,hj⟩ : Fin n)
  have he : (univ.filter (fun t : Fin n => t.val < j+1)) =
      insert k (univ.filter (fun t : Fin n => t.val < j)) := by
    ext t
    simp [k,Fin.ext_iff]
    omega
  unfold firstMax
  rw [he,sup_insert]

variable {a : ∀ i, Fin (f i) → ℤ}

lemma Vec.peak (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Natural O L x (fun i => height (a i)) := by
  obtain ⟨B,hB,hu⟩ := Table.intBound (a:=a) h
  have he : Natural O L x (fun i => firstMax (a i) (f i)) := by
    apply hn.forValue hx (fun i => firstMax (a i)) _ (Small.twoPow hB)
    · intro i j _
      exact Finset.sup_le (fun k _ => hu i k)
    · intro κ p j hj w hw hi hc hs
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).get hw k hc).2
      apply ((hv.less hs hw).pickNat hw hs hv).congr
      intro i
      rw [max_step _ _ (hj i)]
      simp only [decide_eq_true_eq,k]
      split
      · exact (max_eq_right (by omega)).symm
      · exact (max_eq_left (by omega)).symm
    · apply (Natural.const O hx 0).congr
      intro i; simp [firstMax]
  exact he.congr (fun i => by simp [firstMax,height])

lemma Unary.prec (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => precision (f i)) :=
  (Unary.constant O hx 16).mul (hn.pow hx 3) hx

lemma Vec.rounded (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Vec O L x (fun i => coarse (a i)) := by
  have hp := ((hn.prec hx).binary hx).cast hx
  have hh := h.peak hx hn
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  have ha := (h.pull p hi).get hw j hc
  exact ((hp.pull p hi).mul ha hw).edivNat ((hh.reindex p).after hi) hw

end
end BasisSampling.Program.Tape

-- UpdateMatrix
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}

lemma Unary.denomE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => Geometry.Ellipsoid.denom (f i)) :=
  hn.mul (hn.prec hx) hx

lemma Unary.innerE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => inner (f i)) :=
  (hn.prec hx).mul ((hn.denomE hx).pow hx 2) hx

lemma Unary.factorE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => factor (f i)) :=
  ((hn.prec hx).pow hx 2).mul (hn.innerE hx) hx

lemma Unary.strideE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => stride (f i)) :=
  ((hn.prec hx).pow hx 2).mul (hn.denomE hx) hx

lemma Unary.fourE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => precision (f i)^2 + 4) :=
  ((hn.prec hx).pow hx 2).add (Unary.constant O hx 4) hx

lemma Unary.growthE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => growth (f i)) := by
  have he := (hn.fourE hx).mul ((hn.innerE hx).add ((hn.prec hx).pow hx 2) hx) hx
  have ht := ((hn.strideE hx).mul hn hx).mul (hn.prec hx) hx
  exact ((hn.factorE hx).add ht hx).add (hn.mul he hx) hx

lemma Vec.rankUpdate (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Matrices O L x (fun i => rankOne (a i)) := by
  have u := h.rounded hx hn
  have outer := ((hn.fourE hx).binary hx).cast hx
  have innerC := ((hn.innerE hx).binary hx).cast hx
  have d := Matrices.unit O hx hn
  apply Matrices.make hx hn
  intro κ p j k w hw hi hc hd
  have m := (d.pull p hi).get hw j k hc hd
  have left := (innerC.pull p hi).mul m hw
  have right := ((u.pull p hi).get hw j hc).mul ((u.pull p hi).get hw k hd) hw
  apply ((outer.pull p hi).mul (left.sub right hw) hw).congr
  intro i
  simp only [rankOne,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  push_cast
  rfl
end
end BasisSampling.Program.Tape

-- EllipseProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}

def ellipseWord {n : ℕ} (T : Frame n) :=
  frame (ivec T.b) (frame (imat T.A) (bin T.d))

def Ellipse (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (E : ∀ i, Frame (f i)) :=
  Vec O L x (fun i => (E i).b) ∧ Matrices O L x (fun i => (E i).A) ∧
  Natural O L x (fun i => (E i).d)

namespace Ellipse

lemma word (h : Ellipse O L x E) (hx : Sized L x) :
    Computes O L x (fun i => ellipseWord (E i)) :=
  Computes.pair h.1 (Computes.pair h.2.1 h.2.2 hx) hx

lemma decode (h : Computes O L x (fun i => ellipseWord (E i))) :
    Ellipse O L x E := ⟨h.left,h.right.left,h.right.right⟩

lemma pull (h : Ellipse O L x E) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Ellipse (fun i => O (p i)) (fun i => L (p i)) w (fun i => E (p i)) :=
  ⟨h.1.pull p hi,h.2.1.pull p hi,(h.2.2.reindex p).after hi⟩

lemma init (O : ι → Oracle) (hx : Sized L x) (hn : Unary O L x f) :
    Ellipse O L x (fun i => Frame.start (f i)) := by
  refine ⟨?_,?_,Natural.const O hx 1⟩
  · apply Vec.make hx hn
    intro κ p j w hw hi hc
    exact Signed.constant _ hw 0
  · have u := Matrices.unit O hx hn
    have d := (hn.binary hx).cast hx
    apply Matrices.make hx hn
    intro κ p j k w hw hi hc hd
    apply ((d.pull p hi).mul ((u.pull p hi).get hw j k hc hd) hw).congr
    intro i; simp only [Frame.start,Matrix.smul_apply,smul_eq_mul]

lemma move (h : Ellipse O L x E) (hx : Sized L x) (hn : Unary O L x f)
    (ha : Vec O L x a) : Ellipse O L x (fun i => (E i).next (a i)) := by
  have hw : Vec O L x (fun i => (E i).normal (a i)) := h.2.1.vecMul ha hx hn
  have hf := (hn.factorE hx).binary hx
  have hs := ((hn.strideE hx).binary hx).cast hx
  have hv := h.2.1.mulVec (hw.rounded hx hn) hx hn
  refine ⟨?_,h.2.1.mul (hw.rankUpdate hx hn) hx hn,h.2.2.times hf hx⟩
  apply Vec.make hx hn
  intro κ p j w hz hi hc
  have u := ((hf.cast hx).pull p hi).mul ((h.1.pull p hi).get hz j hc) hz
  have v := (hs.pull p hi).mul ((hv.pull p hi).get hz j hc) hz
  apply (u.sub v hz).congr
  intro i
  simp only [Frame.next,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

end Ellipse
end
end BasisSampling.Program.Tape

-- FirstCoordinate
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize

lemma first_iff {n : ℕ} (S : Subsets n) (j : Fin n) (h : S.Nonempty) :
    (j ∈ S ∧ ¬(S.filter (fun k => k < j)).Nonempty) ↔ j = S.min' h := by
  constructor
  · rintro ⟨hj,he⟩
    refine le_antisymm (le_of_not_gt fun hl => ?_) (min'_le S j hj)
    exact he ⟨_,mem_filter.mpr ⟨min'_mem _ _,hl⟩⟩
  · rintro rfl
    refine ⟨min'_mem _ _,?_⟩
    rintro ⟨k,hk⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact (not_lt_of_ge (min'_le S k h₁)) h₂

namespace Mask
variable {S : ∀ i, Subsets (f i)}

lemma any (h : Mask O L x S) (hx : Sized L x) :
    Gate O L x (fun i => decide (S i).Nonempty) := by
  apply ((Unary.constant O hx 0).lt (h.cardinal hx) hx).congr
  intro i; simp [card_pos]

lemma first (h : Mask O L x S) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (j i ∈ S i ∧ ¬((S i).filter (fun k => k < j i)).Nonempty)) := by
  let T := fun i => (S i).filter (fun k => k < j i)
  have he : Mask O L x T := by
    apply (h.dimension hx).vector hx (fun i k => decide (k ∈ T i))
    intro κ p k w hw hi hc
    have mem := (h.pull p hi).mem hw k hc
    have lt : Gate (fun t => O (p t)) (fun t => L (p t)) w
        (fun i => decide (k i < j (p i))) := hc.lt ((hj.reindex p).after hi) hw
    apply (mem.two lt hw (· && ·)).cong
    intro i; simp [T]
  apply ((h.mem hx j hj).two (he.any hx) hx (fun b c => b && !c)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [T,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
end Mask

lemma Ellipse.out (h : Ellipse O L x E) (hx : Sized L x) (hn : Unary O L x f) :
    Mask O L x (fun i => outside (E i)) := by
  apply hn.vector hx (fun i j => decide (j ∈ outside (E i)))
  intro κ p j w hw hi hc
  have b := (h.1.pull p hi).get hw j hc
  have d := ((h.2.2.reindex p).after hi).cast hw
  apply (b.1.two (d.less b hw) hw (· || ·)).cong
  intro i; simp [outside]

lemma Ellipse.order (h : Ellipse O L x E) (hn : Unary O L x f) :
    Positions O L x (fun i => arrange (E i)) := by
  have hc : Comparable O L x (fun i j => -(E i).b j) := by
    intro κ p j k w hw hi hj hk
    have b := h.1.pull p hi
    exact ((b.get hw j hj).neg hw).less ((b.get hw k hk).neg hw) hw
  intro κ p j w hw hi hj
  exact Comparable.sort (a:=fun i j => -(E i).b j) hc hn p j hw hi hj
end
end BasisSampling.Program.Tape

-- CutProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize
variable {F : ∀ i, Subsets (f i) → ℤ}

lemma cut_entry {n : ℕ} (u : Subsets n → ℤ) (e : Frame n) (j : Fin n) :
    Minimize.oracle u e j =
      if (outside e).Nonempty then
        if j ∈ outside e ∧ ¬((outside e).filter (fun k => k < j)).Nonempty then
          if e.b j < 0 then -1 else 1
        else 0
      else gradient u (arrange e) j := by
  by_cases hh : (outside e).Nonempty
  · rw [Minimize.oracle,dif_pos hh,if_pos hh,coordinateCut]
    simp only [first_iff _ _ hh]
    by_cases hj : j = (outside e).min' hh
    · simp [hj]
    simp [hj]
  rw [Minimize.oracle,dif_neg hh,if_neg hh]

lemma Values.cut (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (he : Ellipse O L x E) :
    Vec O L x (fun i => Minimize.oracle (F i) (E i)) := by
  have ht := he.out hx hn
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  have out := ht.pull p hi
  have eb := he.pull p hi
  have n := (hn.reindex p).after hi
  have v := Values.slope (a:=fun t => F (p t)) (σ:=fun t => arrange (E (p t)))
    (h.pull p hi) hw n (eb.order n) j hc
  have sgn := (eb.1.get hw j hc).1.pickInt hw (Signed.constant _ hw (-1))
    (Signed.constant _ hw 1)
  have coord := (out.first hw j hc).pickInt hw sgn (Signed.constant _ hw 0)
  apply ((out.any hw).pickInt hw coord v).congr
  intro i
  simp only [decide_eq_true_eq,cut_entry]

def optWord {n : ℕ} (z : Frame n × Subsets n) :=
  frame (ellipseWord z.1) (setBits z.2)

lemma Values.update (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (he : Ellipse O L x E) {S : ∀ i, Subsets (f i)} (hs : Mask O L x S) :
    Computes O L x (fun i => optWord ((E i).next (Minimize.oracle (F i) (E i)),
      better (F i) (S i) (scan (F i) (arrange (E i)) (f i)))) := by
  have new := he.move hx hn (h.cut hx hn he)
  have best := h.search (σ:=fun i => arrange (E i)) hx hn (he.order hn)
  exact (new.word hx).pair (h.best hx hs best) hx
end
end BasisSampling.Program.Tape

-- StateLength
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize

lemma tab_size {b : ∀ i, Fin (f i) → Bits} (hn : Short L f)
    (entry : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))),
      Sized (fun t => L (p t)) (fun t => b (p t) (j t))) :
    Sized L (fun i => tab (b i)) := by
  apply bounded_rows (l:=fun i => List.ofFn (b i))
  · simpa only [List.length_ofFn] using hn
  · let p : (Σ i, Fin (List.ofFn (b i)).length) → ι := Sigma.fst
    let j := fun t : Σ i, Fin (List.ofFn (b i)).length =>
      (⟨t.2.val,by simpa using t.2.isLt⟩ : Fin (f (p t)))
    simpa only [List.getElem_ofFn,p,j] using entry p j

lemma abs_nat_bound {z : ℤ} {m : ℕ} (h : |z| ≤ (m : ℤ)) : z.natAbs ≤ m := by
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using h)

lemma ellipse_size (hn : Short L f) (hb : Short L g)
    (he : ∀ i, Frame.Within (E i) (2^(g i))) : Sized L (fun i => ellipseWord (E i)) := by
  have hh := Small.twoPow hb
  apply sized_frame
  · apply tab_size (b:=fun i j => intWord ((E i).b j)) hn
    intro κ p j
    apply int_size
    exact (hh.reindex p).below (fun t => abs_nat_bound ((he (p t)).2.1 (j t)))
  apply sized_frame
  · apply tab_size (b:=fun i j => ivec ((E i).A j)) hn
    intro κ p j
    apply tab_size (b:=fun t k => intWord ((E (p t)).A (j t) k)) (hn.reindex p)
    intro μ q k
    apply int_size
    apply (hh.reindex (p ∘ q)).below
    intro t
    exact abs_nat_bound ((he (p (q t))).2.2 (j (q t)) (k t))
  exact (hh.below (fun i => (he i).1)).sized

lemma opt_size {F : ∀ i, Subsets (f i) → ℤ}
    (hn : Short L f) (hg : Short L (fun i => growth (f i))) (hj : Short L g) :
    Sized L (fun i => optWord (optimize (F i) (g i))) := by
  have hb : Short L (fun i => stateBits (f i) (g i)) :=
    (hn.add (.const L 1)).add (hg.mul hj)
  apply sized_frame
  · apply ellipse_size hn hb
    intro i
    rw [Minimize.first]
    exact state_bound _ _
  simpa only [Sized,setBits,List.length_ofFn] using hn
end
end BasisSampling.Program.Tape

-- MinimumProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize
variable {F : ∀ i, Subsets (f i) → ℤ}

lemma Unary.passes (hn : Unary O L x f) (hb : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => rounds (f i) (scale (f i) (g i))) := by
  have n := ((hn.add hb hx).succ.succ.add hn hx).succ
  have r := (Unary.constant O hx 32).mul (hn.pow hx 5) hx
  exact r.mul (n.mul hn hx).succ hx

lemma Values.run (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (ht : Unary O L x g) :
    Computes O L x (fun i => optWord (optimize (F i) (g i))) := by
  apply ht.forNat hx (fun i j => optWord (optimize (F i) j))
  · exact ((Ellipse.init O hx hn).word hx).pair (Mask.empty hn hx) hx
  · intro κ p j hj
    exact opt_size (F:=fun t => F (p t)) (hn.short.reindex p)
      ((hn.growthE hx).short.reindex p) ((ht.short.reindex p).below hj)
  · intro κ p j _ w hw hi hc hs
    let z := fun i => optimize (F (p i)) (j i)
    have he : Ellipse (fun t => O (p t)) (fun t => L (p t)) w (fun t => (z t).1) :=
      Ellipse.decode hs.left
    have hm : Mask (fun t => O (p t)) (fun t => L (p t)) w (fun t => (z t).2) := hs.right
    exact Values.update (F:=fun t => F (p t)) (h.pull p hi) hw ((hn.reindex p).after hi) he hm

lemma minimized {n : ℕ} (u : Subsets n → ℤ) (b : ℕ) :
    Minimize.minimize u b = (optimize u (rounds n (scale n b))).2 := by
  have hh := iterate_eq u (rounds n (scale n b)) 0
  rw [zero_add] at hh
  unfold Minimize.minimize
  rw [show (freeze (Frame.start n),(∅:Subsets n)) = Minimize.save (optimize u 0) from rfl,hh]
  rfl

theorem Values.minimum (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (hb : Unary O L x g) : Mask O L x (fun i => Minimize.minimize (F i) (g i)) := by
  apply (h.run hx hn (hn.passes hb hx)).right.congr
  intro i
  exact congrArg setBits (minimized _ _).symm

end
end BasisSampling.Program.Tape

-- MaskQueries
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

namespace Mask
variable {S T : ∀ i, Subsets (f i)}

lemma equal (h : Mask O L x S) (k : Mask O L x T) (hx : Sized L x) :
    Gate O L x (fun i => decide (S i = T i)) := by
  let D := fun i => (S i \ T i) ∪ (T i \ S i)
  have he : Mask O L x D := by
    apply (h.dimension hx).vector hx (fun i t => decide (t ∈ D i))
    intro κ p j w hw hi hc
    have hu := (h.pull p hi).mem hw j hc
    have hv := (k.pull p hi).mem hw j hc
    apply (hu.two hv hw (fun a b => (a && !b) || (b && !a))).cong
    intro i; simp [D]
  apply ((he.any hx).map (!·)).cong
  intro i
  have hh : ¬(D i).Nonempty ↔ S i = T i := by
    constructor
    · intro hd
      ext t
      by_cases a : t ∈ S i <;> by_cases b : t ∈ T i <;> simp [a,b]
      · exact hd ⟨t,by simp [D,a,b]⟩
      · exact hd ⟨t,by simp [D,a,b]⟩
    · intro e; simp [D,e]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,hh]

lemma least (h : Mask O L x S) (hx : Sized L x) (he : ∀ i, (S i).Nonempty) :
    Unary O L x (fun i => ((S i).min' (he i)).val) := by
  have ht : Mask O L x (fun i => Iio ((S i).min' (he i))) := by
    apply (h.dimension hx).vector hx (fun i j => decide (j ∈ Iio ((S i).min' (he i))))
    intro κ p j w hw hi hc
    let B := fun i => (S (p i)).filter (fun k => k ≤ j i)
    have hh : Mask (fun i => O (p i)) (fun i => L (p i)) w B := by
      have u := h.pull p hi
      apply (u.dimension hw).vector hw (fun i k => decide (k ∈ B i))
      intro μ q k v hv hu hd
      have mb := (u.pull q hu).mem hv k hd
      have le : Gate (fun i => O (p (q i))) (fun i => L (p (q i))) v
          (fun i => decide (k i ≤ j (q i))) := hd.le ((hc.reindex q).after hu) hv
      apply (mb.two le hv (· && ·)).cong
      intro i; simp [B]
    apply ((hh.any hw).map (!·)).cong
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,mem_Iio]
    constructor
    · intro hb
      exact lt_of_not_ge (fun hle => hb ⟨_,mem_filter.mpr ⟨min'_mem _ _,hle⟩⟩)
    · rintro hj ⟨k,hk⟩
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
      exact (not_lt_of_ge ((min'_le _ _ h₁).trans h₂)) hj
  exact (ht.cardinal hx).congr (fun _ => Fin.card_Iio _)

end Mask
end
end BasisSampling.Program.Tape

-- InputChain
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize
variable {s : ι → Instance}

lemma Computes.budgetN (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => N (s i).p) :=
  ((h.dim hx).add (h.length hx) hx).succ.succ

lemma Computes.forcedSet (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Mask O L x (fun i => forced (observed (O i)) (s i).p (j i)) := by
  apply (h.dim hx).vector hx
    (fun i k => decide (k ∈ forced (observed (O i)) (s i).p (j i)))
  intro κ p k w hw hi hc
  let a := fun t => forceZ (observed (O (p t))) (s (p t)).p (j (p t)) (k t)
  have he := hi.seq (h.reindex p)
  have hf : Values (fun t => O (p t)) (fun t => L (p t)) w a := by
    intro μ q T v hv hu ht
    exact he.forceValues (fun t => j (p t)) k ((hj.reindex p).after hi) hc q T hv hu ht
  have hb := (Unary.constant (fun t => O (p t)) hw 2).mul (he.budgetN hw) hw
  have min := hf.minimum hw (he.dim hw) hb
  apply ((Signed.constant _ hw 0).less (hf.eval hw min) hw).cong
  intro i; simp [a,forced]

lemma Computes.classLabel (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Unary O L x (fun i => label (forced (observed (O i)) (s i).p) (j i)) := by
  let M := fun i => forced (observed (O i)) (s i).p
  let C := fun i => univ.filter (fun t => M i t = M i (j i))
  have b := h.forcedSet hx j hj
  have n := h.dim hx
  have hc : Mask O L x C := by
    apply n.vector hx (fun i t => decide (t ∈ C i))
    intro κ p k w hw hi hd
    have e := (hi.seq (h.reindex p)).forcedSet hw k hd
    apply (e.equal (b.pull p hi) hw).cong
    intro i; simp [C,M]
  have he : ∀ i, (C i).Nonempty := fun i => ⟨j i,by simp [C]⟩
  exact ((b.cardinal hx).mul n hx).add (hc.least hx he) hx

theorem Computes.chainOrder (h : Computes O L x (fun i => (s i).input))
    (hx : Sized L x) :
    Positions O L x (fun i => Minimize.orderOf (observed (O i)) (s i).p) := by
  let a := fun i => label (forced (observed (O i)) (s i).p)
  have hc : Comparable O L x a := by
    intro κ p j k w hw hi hj hk
    have q := hi.seq (h.reindex p)
    exact (q.classLabel hw j hj).lt (q.classLabel hw k hk) hw
  intro κ p j w hw hi hj
  have ht := Comparable.sort (a:=a) hc (h.dim hx) p j hw hi hj
  simpa only [a,Minimize.orderOf,Vector.getElem_ofFn,Fin.eta] using ht

theorem Computes.orderPositions
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hx : Sized L x) :
    Positions (fun i => (s i).oracle) L x (fun i => (s i).order) := by
  intro κ p j w hw hi hj
  exact h.chainOrder hx p j hw hi hj

end
end BasisSampling.Program.Tape

-- BothOrders
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Ordinary.positions (k : ℕ) :
    Positions (fun i : Ordinary k => i.s.oracle) size word (fun i => i.s.order) := by
  intro κ p j w hw hi hj
  exact Computes.orderPositions (s:=fun i : Ordinary k => i.s) (read k).1
    (input_bound k) p j hw hi hj

lemma Repair.positions :
    Positions (fun i : Repair => i.s.oracle) size word (fun i => i.s.order) := by
  intro κ p j w hw hi hj
  exact Computes.orderPositions (s:=fun i : Repair => i.s) read.2.1
    input_bound p j hw hi hj
end
end BasisSampling.Program.Tape

-- DetLength
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Determinant
variable {M : ∀ i, Mat (f i)}

lemma table_length {n : ℕ} (a : Fin n → Bits) (j : Fin n) : (a j).length ≤ (tab a).length := by
  have he (u : Bits) (l : List Bits) (hu : u ∈ l) : u.length ≤ (rows l).length := by
    induction l with
    | nil => simp at hu
    | cons v l ih =>
      rw [rows_cons,frame_length]
      rcases List.mem_cons.mp hu with rfl|e
      · omega
      · exact (ih e).trans (Nat.le_add_left _ _)
  exact he _ _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

lemma matrixBound {n : ℕ} (A : Mat n) :
    Bounded A (2 ^ (2 * (n + (imat A).length))) := by
  intro i j
  have h := (table_length (fun k => intWord (A i k)) j).trans
    (table_length (fun k => ivec (A k)) i)
  rw [intWord,List.length_cons,bin_len] at h
  change (A i j).natAbs.log2+1+1 ≤ (imat A).length at h
  have e : (A i j).natAbs ≤ 2 ^ (2 * (n + (imat A).length)) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Int.natCast_natAbs]
  exact_mod_cast e

lemma matrix_size (hn : Short L f) (hb : Short L g)
    (hM : ∀ i, Bounded (M i) (2^(g i))) : Sized L (fun i => imat (M i)) := by
  apply tab_size (b:=fun i j => ivec (M i j)) hn
  intro κ p j
  apply tab_size (b:=fun t k => intWord (M (p t) (j t) k)) (hn.reindex p)
  intro μ q k
  apply int_size
  apply ((Small.twoPow hb).reindex (p ∘ q)).below
  intro t
  apply abs_nat_bound
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hM _ _ _

def detWord {n : ℕ} (u : ℤ × Mat n) := frame (intWord u.1) (imat u.2)

lemma det_size (hn : Short L f) (hk : Short L g) (hm : Sized L (fun i => imat (M i))) :
    Sized L (fun i => detWord (compute (M i) (g i))) := by
  have hb := ((Short.const L 4).mul (hn.add hm)).mul hk
  have h (i : ι) := record_bits (M:=M i) (by simp) (matrixBound (M i)) (g i)
  apply sized_frame
  · apply int_size
    apply (Small.twoPow hb).below
    intro i
    apply abs_nat_bound
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (h i).1
  exact matrix_size hn hb (fun i => (h i).2)
end
end BasisSampling.Program.Tape

-- DetProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Determinant
variable {M : ∀ i, Mat (f i)}

lemma Matrices.trace (h : Matrices O L x M) (hx : Sized L x) (hn : Unary O L x f) :
    Signed O L x (fun i => (M i).trace) := by
  have v : Vec O L x (fun i j => M i j j) := by
    apply Vec.make hx hn
    intro κ p j w hw hi hc
    exact (h.pull p hi).get hw j j hc hc
  exact v.sum hx hn

lemma Matrices.updateDet (h : Matrices O L x M) (hx : Sized L x) (hn : Unary O L x f)
    (hj : Unary O L x g) {v : ∀ i, ℤ × Mat (f i)}
    (hp : Computes O L x (fun i => detWord (v i))) :
    Computes O L x (fun i => detWord (Determinant.tick (M i) (g i) (v i))) := by
  have u : Matrices O L x (fun i => (v i).2) := hp.right
  have B := u.mul h hx hn
  have c := ((B.trace hx hn).neg hx).edivNat (hj.succ.binary hx) hx
  let d := fun i => (-((v i).2 * M i).trace) / (↑(g i)+1:ℤ)
  have hc : Signed O L x d := c.congr (by intro i; simp [d])
  have e := Matrices.unit O hx hn
  have t : Matrices O L x (fun i => d i • (1 : Mat (f i)) + (v i).2 * M i) := by
    apply Matrices.make hx hn
    intro κ p j k w hw hi ha hb
    have r := (hc.pull p hi).mul ((e.pull p hi).get hw j k ha hb) hw
    apply (r.add ((B.pull p hi).get hw j k ha hb) hw).congr
    intro i; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact (hc.word hx).pair t hx

lemma Unary.alternating (h : Unary O L x f) (hx : Sized L x) :
    Signed O L x (fun i => (-1:ℤ)^(f i)) := by
  apply Computes.integer
  apply h.forNat hx (fun _ j => intWord ((-1:ℤ)^j))
  · simpa only [pow_zero] using Computes.constant O hx (intWord 1)
  · intro κ p j _
    apply int_size
    simp only [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow]
    exact Small.ofShort (Short.const _ _)
  · intro κ p j _ w hw hi hc hs
    apply ((hs.integer.neg hw).word hw).congr
    intro i; simp [pow_succ]

theorem Matrices.determinant (h : Matrices O L x M) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => (M i).det) := by
  have hr : Computes O L x (fun i => detWord (compute (M i) (f i))) := by
    apply hn.forNat hx (fun i k => detWord (compute (M i) k))
    · exact (Computes.constant O hx (intWord 1)).pair (Matrices.unit O hx hn) hx
    · intro κ p j hj
      exact det_size (M:=fun t => M (p t)) (hn.short.reindex p)
        ((hn.short.reindex p).below hj) (Short.reindex (Computes.size h) p)
    · intro κ p j hj w hw hi hc hs
      exact (h.pull p hi).updateDet hw ((hn.reindex p).after hi) hc
        (v:=fun t => compute (M (p t)) (j t)) hs
  apply ((hn.alternating hx).mul hr.left.integer hx).congr
  intro i
  simpa only [value,Fintype.card_fin] using value_eq (M i)
end
end BasisSampling.Program.Tape

-- FindIndex
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Unary.filtered (hf : Unary O L x f) (hx : Sized L x)
    (A : ι → Finset ℕ) (sub : ∀ i, A i ⊆ range (f i))
    (test : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w
        (fun i => decide ((j i).val ∈ A (p i)))) :
    Unary O L x (fun i => (A i).card) := by
  let S := fun i => univ.filter (fun j : Fin (f i) => j.val ∈ A i)
  have h : Mask O L x S := by
    apply hf.vector hx (fun i j => decide (j ∈ S i))
    intro κ p j w hw hi hc
    exact (test p j hw hi hc).cong (by intro i; simp [S])
  apply (h.cardinal hx).congr
  intro i
  have he : (S i).image Fin.val = A i := by
    ext k
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_filter.mp hj).2
    · intro hk
      exact ⟨⟨k,mem_range.mp (sub i hk)⟩,by simp [S,hk],rfl⟩
  rw [←he,card_image_of_injective _ Fin.val_injective]

lemma Unary.locate (hf : Unary O L x f) (hx : Sized L x)
    (a : ∀ i, Fin (f i))
    (test : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => decide (j i = a (p i)))) :
    Unary O L x (fun i => (a i).val) := by
  have h : Mask O L x (fun i => {a i}) := by
    apply hf.vector hx (fun i j => decide (j ∈ ({a i} : Finset _)))
    intro κ p j w hw hi hc
    exact (test p j hw hi hc).cong (by intro i; simp)
  apply (h.least hx (fun _ => singleton_nonempty _)).congr
  intro i; simp

lemma Positions.inverse {σ : ∀ i, Order (f i)} (h : Positions O L x σ)
    (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i))
    (ha : Unary O L x (fun i => (a i).val)) :
    Unary O L x (fun i => ((σ i).symm (a i)).val) := by
  apply hn.locate hx (fun i => (σ i).symm (a i))
  intro κ p j w hw hi hc
  apply ((h p j hw hi hc).equal ((ha.reindex p).after hi) hw).cong
  intro i
  simp [Fin.val_inj,Equiv.eq_symm_apply]
end
end BasisSampling.Program.Tape

-- FreeCounts
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
abbrev Instance.AxisIndex (s : Instance) := Axis s.I s.p s.order

abbrev Instance.active (s : Instance) := free s.I s.p s.order
abbrev Instance.fixedCuts (s : Instance) := tight s.I s.p s.order

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h hx

lemma cutTest (k : ∀ i, Fin ((s i).n+1)) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Gate (fun i => (s i).oracle) L x (fun i => decide ((k i).val ∈ (s i).fixedCuts)) := by
  have v := h.slack hx (Positions.prefixMask (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx) hk)
  apply (v.2.equal ((Unary.constant _ hx 0).binary hx) hx).cong
  intro i
  rw [Instance.fixedCuts,←cuts_eq (s i).hm (independence_ok (s i).I)]
  change decide (Int.natAbs (slackZ (independence (s i).I) _ _) = 0) = _
  simp [cutsZ,(k i).isLt]

lemma freeTest (k : ∀ i, Fin ((s i).n+1)) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Gate (fun i => (s i).oracle) L x (fun i => decide ((k i).val ∈ (s i).active)) := by
  apply ((h.cutTest hx k hk).map (!·)).cong
  intro i; simp [Instance.active,free,(k i).isLt,Instance.fixedCuts]

lemma dimensionOf :
    Unary (fun i => (s i).oracle) L x (fun i => (s i).dim) := by
  apply (h.dim hx).succ.filtered hx (fun i => (s i).active) (fun _ => sdiff_subset)
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).freeTest hw j hc

lemma cutCount (hk : Unary (fun i => (s i).oracle) L x f) :
    Unary (fun i => (s i).oracle) L x (fun i => sectionOf (s i).fixedCuts (f i)) := by
  apply (h.dim hx).succ.filtered hx (fun i => ((s i).fixedCuts.filter (· ≤ f i)))
    (fun _ => (filter_subset _ _).trans (filter_subset _ _))
  intro κ p j w hw hi hc
  have a := (hi.seq (h.reindex p)).cutTest hw j hc
  apply (a.two (hc.le ((hk.reindex p).after hi) hw) hw (· && ·)).cong
  intro i; simp

lemma freeCount (hk : Unary (fun i => (s i).oracle) L x f) :
    Unary (fun i => (s i).oracle) L x (fun i => ((s i).active.filter (· < f i)).card) := by
  apply (h.dim hx).succ.filtered hx (fun i => ((s i).active.filter (· < f i)))
    (fun _ => (filter_subset _ _).trans sdiff_subset)
  intro κ p j w hw hi hc
  have a := (hi.seq (h.reindex p)).freeTest hw j hc
  apply (a.two (hc.lt ((hk.reindex p).after hi) hw) hw (· && ·)).cong
  intro i; simp

end Computes
end
end BasisSampling.Program.Tape

-- AxisProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}


lemma length_rank (A : Finset ℕ) (k : A) :
    (A.filter (· < k.val)).card = ((A.orderIsoOfFin rfl).symm k).val := by
  let e := A.orderIsoOfFin rfl
  have he : (Iio (e.symm k)).image (fun j => (e j).val) = A.filter (· < k.val) := by
    ext z
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(e j).property,show e j < k from by
        simpa using e.strictMono (mem_Iio.mp hj)⟩
    · rintro ⟨hz,hk⟩
      exact ⟨e.symm ⟨z,hz⟩,mem_Iio.mpr (e.symm.strictMono (show (⟨z,hz⟩ : A) < k from hk)),
        by simp⟩
  have hinj : Function.Injective (fun j => (e j).val) :=
    fun _ _ ht => e.injective (Subtype.ext ht)
  rw [←he,card_image_of_injective _ hinj,Fin.card_Iio]

namespace Instance
def coordinate (s : Instance) (j : Fin s.dim) : Fin (s.n+1) :=
  ⟨(s.layout.symm j).val,mem_range.mp (mem_sdiff.mp (s.layout.symm j).property).1⟩

lemma eq_coordinate (s : Instance) (k : Fin (s.n+1)) (j : Fin s.dim) :
    k = s.coordinate j ↔ k.val ∈ s.active ∧ (s.active.filter (· < k.val)).card = j.val := by
  constructor
  · rintro rfl
    refine ⟨(s.layout.symm j).property,?_⟩
    have r := length_rank s.active (s.layout.symm j)
    exact r.trans (congrArg Fin.val (s.layout.apply_symm_apply j))
  · rintro ⟨h,hc⟩
    let a : s.AxisIndex := ⟨k.val,h⟩
    have he : s.layout a = j :=
      Fin.ext ((length_rank s.active a).symm.trans hc)
    rw [←he]
    apply Fin.ext
    simp [coordinate,a]
end Instance

lemma Computes.axisLength
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, Fin (s i).dim) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => ((s i).layout.symm (j i)).val) := by
  apply (h.dim hx).succ.locate hx (fun i => (s i).coordinate (j i))
  intro κ p k w hw hi hc
  have r := hi.seq (h.reindex p)
  have he := (r.freeCount hw hc).equal ((hj.reindex p).after hi) hw
  apply ((r.freeTest hw k hc).two he hw (· && ·)).cong
  intro i; simp [Instance.eq_coordinate]

lemma Computes.axisRank
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, (s i).AxisIndex) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => ((s i).layout (j i)).val) :=
  (h.freeCount hx hj).congr (fun i => length_rank (s i).active (j i))
end
end BasisSampling.Program.Tape

-- RayProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}


lemma permuted_bit {n : ℕ} (σ : Order n) (S : Subsets n) (k : ℕ) :
    Minimize.bitAt σ S k = if (S.filter (fun t => (σ t).val = k)).Nonempty then 1 else 0 := by
  by_cases h : k < n
  · have hh : (S.filter (fun t => (σ t).val = k)).Nonempty ↔ σ.symm ⟨k,h⟩ ∈ S := by
      constructor
      · rintro ⟨t,ht⟩
        obtain ⟨hs,he⟩ := mem_filter.mp ht
        have eq : σ t = ⟨k,h⟩ := Fin.ext he
        rwa [←eq,Equiv.symm_apply_apply]
      · intro ht
        exact ⟨_,mem_filter.mpr ⟨ht,by simp⟩⟩
    simp [Minimize.bitAt,h,hh]
  · have hh : ¬(S.filter (fun t => (σ t).val = k)).Nonempty := by
      rintro ⟨t,ht⟩
      exact h ((mem_filter.mp ht).2 ▸ (σ t).isLt)
    simp [Minimize.bitAt,h,hh]

lemma Positions.bitValue {σ : ∀ i, Order (f i)} (h : Positions O L x σ)
    (hx : Sized L x) {S : ∀ i, Subsets (f i)} (hs : Mask O L x S) (hk : Unary O L x g) :
    Signed O L x (fun i => Minimize.bitAt (σ i) (S i) (g i)) := by
  let A := fun i => (S i).filter (fun t => (σ i t).val = g i)
  have he : Mask O L x A := by
    apply (hs.dimension hx).vector hx (fun i t => decide (t ∈ A i))
    intro κ p j w hw hi hc
    have mem := (hs.pull p hi).mem hw j hc
    have eq := (h p j hw hi hc).equal ((hk.reindex p).after hi) hw
    apply (mem.two eq hw (· && ·)).cong
    intro i; simp [A]
  apply ((he.any hx).pickInt hx (Signed.constant _ hx 1) (Signed.constant _ hx 0)).congr
  intro i; simp [permuted_bit,A]

abbrev Instance.Perm (s : Instance) := Admissible s.I s.p s.order
abbrev Instance.Columns (s : Instance) := Choice s.I s.p s.order

lemma Positions.rayValue {τ : ∀ i, (s i).Perm} (h : Positions O L x (fun i => (τ i).val))
    (hx : Sized L x) {S : ∀ i, Subsets (s i).n} (hs : Mask O L x S)
    (j : ∀ i, (s i).AxisIndex) (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => rayZ (τ i) (S i) (j i)) :=
  (h.bitValue hx hs (hj.sub (Unary.constant O hx 1) hx)).sub (h.bitValue hx hs hj) hx

lemma ray_entry (s : Instance) (τ σ : s.Perm) (i j : s.AxisIndex) :
    rayZ τ (pre σ.val j.val) i = intTransform τ σ i j := by
  apply Int.cast_injective (α:=ℝ)
  rw [rayZ_eq,ray_pre s.hm s.hp,←int_map]
  rfl

lemma Positions.change {τ σ : ∀ i, (s i).Perm} (h : Positions O L x (fun i => (τ i).val))
    (u : Positions O L x (fun i => (σ i).val)) (hx : Sized L x)
    (hn : Unary O L x (fun i => (s i).n))
    (a b : ∀ i, (s i).AxisIndex) (ha : Unary O L x (fun i => (a i).val))
    (hb : Unary O L x (fun i => (b i).val)) :
    Signed O L x (fun i => intTransform (τ i) (σ i) (a i) (b i)) :=
  (Positions.rayValue (τ:=τ) h hx (u.prefixMask hx hn hb) a ha).congr
    (fun i => ray_entry (s i) _ _ _ _)
end
end BasisSampling.Program.Tape

-- ColumnStorage
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

def permutationWord {n : ℕ} (a : Order n) : Bits := tab (fun j => marks (a j).val)

lemma Positions.word (h : Positions O L x σ) (hx : Sized L x) (hn : Unary O L x f) :
    Computes O L x (fun i => permutationWord (σ i)) := by
  apply Table.make (a:=fun i j => marks (σ i j).val) hx hn
  intro κ p j w hw hi hc
  exact h p j hw hi hc

lemma Computes.positions (h : Computes O L x (fun i => permutationWord (σ i))) :
    Positions O L x σ := by
  intro κ p j w hw hi hc
  exact Table.read (a:=fun i k => marks (σ (p i) k).val) (hi.seq (h.reindex p)) hw j hc

lemma permutation_size (hn : Short L f) : Sized L (fun i => permutationWord (σ i)) := by
  apply tab_size (b:=fun i j => marks (σ i j).val) hn
  intro κ p j
  exact marks_size ((hn.reindex p).below (fun i => (σ (p i) (j i)).isLt.le))

def pairWord (s : Instance) (a : s.Perm × s.AxisIndex) :=
  frame (permutationWord a.1.val) (marks a.2.val)

def columnsWord (s : Instance) (c : s.Columns) :=
  tab (fun j => pairWord s (c (s.layout.symm j)))

lemma columns_size (hn : Short L (fun i => (s i).n)) (hd : Short L (fun i => (s i).dim)) :
    Sized L (fun i => columnsWord (s i) (c i)) := by
  apply tab_size (b:=fun i j => pairWord (s i) (c i ((s i).layout.symm j))) hd
  intro κ p j
  let a := fun i => c (p i) ((s (p i)).layout.symm (j i))
  refine sized_frame (permutation_size (σ:=fun i => (a i).1.val) (hn.reindex p)) (marks_size ?_)
  apply (hn.reindex p).below
  intro i
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp (a i).2.property).1)

def StoredColumns (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {s : ι → Instance} (c : ∀ i, (s i).Columns) :=
  Computes O L x (fun i => columnsWord (s i) (c i))

lemma StoredColumns.pull (h : StoredColumns O L x c)
    (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    StoredColumns (s:=fun i => s (p i)) (fun i => O (p i)) (fun i => L (p i)) w (fun i => c (p i)) :=
  hi.seq (Computes.reindex h p)

lemma StoredColumns.lookup (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Computes (fun i => (s i).oracle) L x (fun i => pairWord (s i) (c i (a i))) := by
  have hh := Table.read (a:=fun i j => pairWord (s i) (c i ((s i).layout.symm j)))
    v hx (fun i => (s i).layout (a i)) (h.axisRank hx a ha)
  exact hh.congr (by intro i; simp)

lemma StoredColumns.make
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (field : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => pairWord (s (p i)) (c (p i) (j i)))) :
    StoredColumns (fun i => (s i).oracle) L x c := by
  apply Table.make (a:=fun i j => pairWord (s i) (c i ((s i).layout.symm j))) hx (h.dimensionOf hx)
  intro κ p j w hw hi hc
  exact field p _ hw hi ((hi.seq (h.reindex p)).axisLength hw j hc)
end
end BasisSampling.Program.Tape

-- ColumnDet
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

lemma Computes.zdet
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (A : ∀ i, ZMat (s i).I (s i).p (s i).order)
    (read : ∀ {κ : Type} (p : κ → ι) (j k : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (k i).val) →
      Signed (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => A (p i) (j i) (k i))) :
    Signed (fun i => (s i).oracle) L x (fun i => detZ (A i)) := by
  let M := fun i => (A i).submatrix (s i).layout.symm (s i).layout.symm
  have hd := h.dimensionOf hx
  have H : Matrices (fun i => (s i).oracle) L x M := by
    apply Matrices.make hx hd
    intro κ p j k w hw hi hj hk
    have e := hi.seq (h.reindex p)
    exact read p _ _ hw hi (e.axisLength hw j hj) (e.axisLength hw k hk)
  apply (H.determinant hx hd).congr
  intro i
  rw [detZ_eq]
  exact Matrix.det_submatrix_equiv_self _ _

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include v h hx

lemma selectedPrefix (k : ∀ i, (s i).AxisIndex) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Mask (fun i => (s i).oracle) L x
      (fun i => pre (c i (k i)).1.val (c i (k i)).2.val) := by
  have hh := v.lookup h hx k hk
  exact Positions.prefixMask (σ:=fun i => (c i (k i)).1.val)
    hh.left.positions hx (h.dim hx) hh.right

lemma factor (k : ∀ i, (s i).AxisIndex) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Signed (fun i => (s i).oracle) L x
      (fun i => factorAt (independence (s i).I) (c i) (k i)) :=
  h.slack hx (v.selectedPrefix h hx k hk)

lemma entry (j k : ∀ i, (s i).AxisIndex)
    (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Signed (fun i => (s i).oracle) L x
      (fun i => intFrame (s i).base (c i) (j i) (k i)) := by
  have a := Positions.rayValue (τ:=fun i => (s i).base) (h.orderPositions hx) hx
    (v.selectedPrefix h hx k hk) j hj
  apply (((h.common hx).cast hx).mul a hx).congr
  intro i
  rw [ray_entry (s i) (s i).base (c i (k i)).1 (j i) (c i (k i)).2]
  rfl

lemma determinant :
    Signed (fun i => (s i).oracle) L x (fun i => detZ (intFrame (s i).base (c i))) := by
  apply h.zdet hx
  intro κ p j k w hw hi hj hk
  exact (v.pull p hi).entry (hi.seq (h.reindex p)) hw j k hj hk

end StoredColumns
end
end BasisSampling.Program.Tape

-- SeparationProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

lemma Signed.abs {a : ι → ℤ} (h : Signed O L x a) (hx : Sized L x) :
    Signed O L x (fun i => |a i|) :=
  (h.2.cast hx).congr (fun _ => Int.natCast_natAbs _)

lemma Computes.iterations (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => 3*N (s i).p ^ 2) :=
  (Unary.constant O hx 3).mul ((h.budgetN hx).pow hx 2) hx

lemma Computes.pivotBudget (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => budget (s i).p) :=
  ((h.iterations hx).add ((Unary.constant O hx 2).mul (h.budgetN hx) hx) hx).succ.succ

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
include v h hx ha

lemma replaceDet {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Signed (fun i => (s i).oracle) L x (fun i =>
      detZ (replaced (independence (s i).I) (s i).base (c i) (a i) (S i))) := by
  have b := v.factor h hx a ha
  apply h.zdet hx
  intro κ p j k w hw hi hj hk
  have e := hi.seq (h.reindex p)
  have old := (v.pull p hi).entry e hw j k hj hk
  have r := Positions.rayValue (τ:=fun t => (s (p t)).base) (e.orderPositions hw) hw
    (hs.pull p hi) j hj
  have eq := hk.equal ((ha.reindex p).after hi) hw
  apply (eq.pickInt hw (r.mul (b.pull p hi) hw) old).congr
  intro i
  rw [replaced,Matrix.updateCol_apply]
  by_cases he : k i = a (p i)
  · rw [if_pos he,if_pos (decide_eq_true (congrArg Subtype.val he))]
  · rw [if_neg he,if_neg (fun ht => he (Subtype.ext (of_decide_eq_true ht)))]

lemma testValue {b : ι → ℤ} (hb : Signed (fun i => (s i).oracle) L x b)
    {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Signed (fun i => (s i).oracle) L x (fun i =>
      testZ (independence (s i).I) (s i).base (c i) (a i) (b i) (S i)) := by
  have l := (Signed.constant _ hx 2).mul ((v.determinant h hx).abs hx) hx
  have r := hb.mul ((h.common hx).cast hx) hx
  exact (l.mul (h.slack hx hs) hx).sub (r.mul (v.replaceDet h hx a ha hs) hx) hx

theorem minimizingSet {b : ι → ℤ} (hb : Signed (fun i => (s i).oracle) L x b) :
    Mask (fun i => (s i).oracle) L x (fun i =>
      witness (independence (s i).I) (s i).base (c i) (a i) (b i)) := by
  have ht : Values (fun i => (s i).oracle) L x (fun i =>
      testZ (independence (s i).I) (s i).base (c i) (a i) (b i)) := by
    intro κ p S w hw hi hs
    exact (v.pull p hi).testValue (hi.seq (h.reindex p)) hw (fun i => a (p i))
      ((ha.reindex p).after hi) (hb.pull p hi) hs
  exact ht.minimum hx (h.dim hx) (h.pivotBudget hx)

end StoredColumns
end
end BasisSampling.Program.Tape

-- BlockProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

def sectionNumber (s : Instance) (j : Fin s.n) :=
  sectionOf (cutsZ (independence s.I) s.p s.order) (s.order j).val

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h hx

lemma blockNumber (j : ∀ i, Fin (s i).n) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => sectionNumber (s i) (j i)) := by
  have t := h.orderPositions hx id j hx (Computes.refl _ hx) hj
  apply (h.cutCount hx t).congr
  intro i
  rw [sectionNumber,cuts_eq (s i).hm (independence_ok (s i).I)]
  rfl

lemma byBlocks {α : ι → Type} [∀ i, LinearOrder (α i)]
    (a : ∀ i, Fin (s i).n → α i)
    (u : Comparable (fun i => (s i).oracle) L x a) :
    Positions (fun i => (s i).oracle) L x (fun i =>
      (sortKey (s i).hm (independence_ok (s i).I) (s i).p (s i).order (a i)).val) := by
  let b := fun i j => toLex (sectionNumber (s i) j,a i j)
  have he : Comparable (fun i => (s i).oracle) L x b := by
    intro κ p j k w hw hi hj hk
    have e := hi.seq (h.reindex p)
    have l := e.blockNumber hw j hj
    have r := e.blockNumber hw k hk
    have t := u p j k hw hi hj hk
    apply (Gate.three (l.lt r hw) (l.equal r hw) t hw (fun i j k => i || (j && k))).cong
    intro i
    simp [b,Prod.Lex.toLex_lt_toLex]
  intro κ p j w hw hi hj
  exact Comparable.sort (a:=b) he (h.dim hx) p j hw hi hj

lemma markedPositions {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Positions (fun i => (s i).oracle) L x (fun i =>
      (markOrder (s i).hm (independence_ok (s i).I) (s i).p (s i).order (S i)).val) := by
  apply h.byBlocks hx (fun i j => if j ∈ S i then (0:ℕ) else 1)
  intro κ p j k w hw hi hj hk
  have r := hs.pull p hi
  apply ((r.mem hw j hj).two (r.mem hw k hk) hw (fun a b => a && !b)).cong
  intro i
  by_cases a : j i ∈ S (p i) <;> by_cases b : k i ∈ S (p i) <;> simp [a,b]
end Computes
end
end BasisSampling.Program.Tape

-- ProductProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def intProduct {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :=
  ∏ t : Fin n, if t.val < j then a t else 1

lemma int_mul_step {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    intProduct a (j+1) = intProduct a j * a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 1) =
      (if t.val < j then a t else 1) * (if t = k then a t else 1) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [intProduct,he,prod_mul_distrib]
  simp [k]

lemma int_prod_bound {n b : ℕ} (a : Fin n → ℤ) (h : ∀ i, (a i).natAbs ≤ 2^b)
    (j : ℕ) (hj : j ≤ n) : (intProduct a j).natAbs ≤ 2^(b*n) := by
  have hh : (intProduct a j).natAbs ≤ 2^(b*j) := by
    induction j with
    | zero => simp [intProduct]
    | succ j ih =>
      rw [int_mul_step a j hj,Int.natAbs_mul,Nat.mul_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (h _)
  exact hh.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hj))

lemma Table.prodInt {a : ∀ i, Fin (f i) → ℤ}
    (h : Table O L x (fun i j => intWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => ∏ j, a i j) := by
  obtain ⟨B,hB,hu⟩ := h.intBound
  have hs := Small.twoPow (hB.mul hn.short)
  have hh : Computes O L x (fun i => intWord (intProduct (a i) (f i))) := by
    apply hn.forNat hx (fun i j => intWord (intProduct (a i) j))
    · apply (Computes.constant O hx (intWord 1)).congr
      intro i; simp [intProduct]
    · intro κ p j hj
      apply int_size
      exact (hs.reindex p).below (fun t => int_prod_bound _ (hu _) _ (hj t))
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).integer
      apply ((hp.integer.mul hv hw).word hw).congr
      intro t; rw [int_mul_step _ _ (hj t)]
  exact hh.integer.congr (fun i => by simp [intProduct])
end
end BasisSampling.Program.Tape

-- TrialProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include v h hx

lemma product : Signed (fun i => (s i).oracle) L x
    (fun i => productZ (independence (s i).I) (c i)) := by
  let a := fun i j => factorAt (independence (s i).I) (c i) ((s i).layout.symm j)
  have f : Table (fun i => (s i).oracle) L x (fun i j => intWord (a i j)) := by
    apply Table.make hx (h.dimensionOf hx)
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    exact ((v.pull p hi).factor e hw _ (e.axisLength hw j hc)).word hw
  apply (f.prodInt hx (h.dimensionOf hx)).congr
  intro i
  exact Equiv.prod_comp (s i).layout.symm (factorAt (independence (s i).I) (c i))

lemma better (u : StoredColumns (fun i => (s i).oracle) L x d) :
    Gate (fun i => (s i).oracle) L x
      (fun i => wins (independence (s i).I) (s i).base (c i) (d i)) := by
  have a := (Signed.constant _ hx 2).mul ((v.determinant h hx).abs hx) hx
  have b := (u.determinant h hx).abs hx
  exact (a.mul (u.product h hx) hx).less (b.mul (v.product h hx) hx) hx

lemma update (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    {z : ∀ i, (s i).Perm × (s i).AxisIndex}
    (hz : Computes (fun i => (s i).oracle) L x (fun i => pairWord (s i) (z i))) :
    StoredColumns (fun i => (s i).oracle) L x (fun i => Function.update (c i) (a i) (z i)) := by
  apply StoredColumns.make h hx
  intro κ p j w hw hi hc
  have eq := hc.equal ((ha.reindex p).after hi) hw
  have e := hi.seq (h.reindex p)
  apply (Computes.choose eq hw (hi.seq (hz.reindex p)) ((v.pull p hi).lookup e hw j hc)).congr
  intro i
  by_cases he : j i = a (p i)
  · rw [if_pos (decide_eq_true (congrArg Subtype.val he)), he, Function.update_self]
  · rw [if_neg (fun ht => he (Subtype.ext (of_decide_eq_true ht))), Function.update_of_ne he]

theorem trial (a k : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val))
    (b : Bool) :
    StoredColumns (fun i => (s i).oracle) L x (fun i =>
      candidate (s i).hm (independence_ok (s i).I) (s i).base (c i) (a i,b,k i)) := by
  have hm := v.minimizingSet h hx a ha (Signed.constant _ hx (signOf b))
  let y := fun i => markOrder (s i).hm (independence_ok (s i).I) (s i).p (s i).order
    (witness (independence (s i).I) (s i).base (c i) (a i) (signOf b))
  have hs := Positions.word (σ:=fun i => (y i).val) (h.markedPositions hx hm) hx (h.dim hx)
  exact v.update h hx a ha (z:=fun i => (y i,k i)) (hs.pair hk hx)

end StoredColumns

lemma Computes.seedColumns
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    StoredColumns (fun i => (s i).oracle) L x (fun i => Polar.initial (s i).base) := by
  have e := Positions.word (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx)
  apply StoredColumns.make h hx
  intro κ p j w hw hi hc
  exact (hi.seq (e.reindex p)).pair hc hw
end
end BasisSampling.Program.Tape

-- AxisScan
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

lemma list_axes (s : Instance) :
    axes s.I s.p s.order = List.ofFn s.layout.symm := by
  apply List.Pairwise.eq_of_mem_iff (r:=(· < ·))
  · exact (Finset.sortedLT_sort (univ : Finset s.AxisIndex)).pairwise
  · apply List.pairwise_ofFn.mpr
    exact (s.active.orderIsoOfFin rfl).strictMono
  · intro j
    exact iff_of_true (mem_axes j)
      (List.mem_ofFn.mpr ⟨s.layout j,s.layout.symm_apply_apply j⟩)

def lastAxes (s : Instance) (r : s.AxisIndex → s.Columns → s.Columns)
    (d : s.Columns) (j : ℕ) :=
  ((List.ofFn s.layout.symm).drop (s.dim-j)).foldr r d

lemma lastAxes_step (s : Instance) (r : s.AxisIndex → s.Columns → s.Columns)
    (d : s.Columns) (j : ℕ) (hj : j < s.dim) :
    lastAxes s r d (j+1) =
      r (s.layout.symm ⟨s.dim-(j+1),by change s.dim-(j+1) < s.dim; omega⟩) (lastAxes s r d j) := by
  unfold lastAxes
  rw [List.drop_eq_getElem_cons (show s.dim-(j+1) < (List.ofFn s.layout.symm).length from by
    rw [List.length_ofFn]; change s.dim-(j+1) < s.dim; omega),List.foldr_cons,List.getElem_ofFn]
  rw [show s.dim-(j+1)+1 = s.dim-j by omega]

lemma StoredColumns.scan (v : StoredColumns (fun i => (s i).oracle) L x d)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (r : ∀ i, (s i).AxisIndex → (s i).Columns → (s i).Columns)
    (step : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex)
        (a : ∀ t, (s (p t)).Columns) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      StoredColumns (fun i => (s (p i)).oracle) (fun i => L (p i)) w a →
      StoredColumns (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => r (p i) (j i) (a i))) :
    StoredColumns (fun i => (s i).oracle) L x
      (fun i => (axes (s i).I (s i).p (s i).order).foldr (r i) (d i)) := by
  have hd := h.dimensionOf hx
  let t := fun i j => lastAxes (s i) (r i) (d i) j
  have hh : Computes (fun i => (s i).oracle) L x
      (fun i => columnsWord (s i) (t i (s i).dim)) := by
    apply hd.forNat hx (fun i j => columnsWord (s i) (t i j))
    · apply Computes.congr v
      intro i
      have he : (List.ofFn (s i).layout.symm).length = (s i).dim := List.length_ofFn
      simp only [t,lastAxes,Nat.sub_zero,List.drop_eq_nil_of_le (le_of_eq he),List.foldr_nil]
    · intro κ p j _
      exact columns_size (c:=fun i => t (p i) (j i)) ((h.dim hx).short.reindex p)
        (hd.short.reindex p)
    · intro κ p j hj w hw hi hc hs
      have e := hi.seq (h.reindex p)
      let k := fun i => (⟨(s (p i)).dim-(j i+1),by have := hj i; omega⟩ : Fin (s (p i)).dim)
      have hk := (e.dimensionOf hw).sub hc.succ hw
      have u := step p _ (fun i => t (p i) (j i)) hw hi (e.axisLength hw k hk) hs
      apply Computes.congr u
      intro i
      unfold t
      rw [lastAxes_step _ _ _ _ (hj i)]
      rfl
  apply hh.congr
  intro i
  simp [list_axes,t,lastAxes]
end
end BasisSampling.Program.Tape

-- PivotScan
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

namespace Instance
abbrev Attempt (s : Instance) := Trial s.I s.p s.order
def offer (s : Instance) (c : s.Columns) (u : s.Attempt) (d : s.Columns) :=
  let v := candidate s.hm (independence_ok s.I) s.base c u
  if wins (independence s.I) s.base c v then v else d

def sweep (s : Instance) (c : s.Columns) (j : s.AxisIndex) (b : Bool) (d : s.Columns) :=
  (axes s.I s.p s.order).foldr (fun k a => s.offer c (j,b,k) a) d

def advance (s : Instance) (c : s.Columns) :=
  (pivot s.hm (independence_ok s.I) s.base c).getD c

lemma first_offer (s : Instance) (c : s.Columns) (l : List s.Attempt) :
    l.foldr (s.offer c) c =
      ((l.find? fun u => wins (independence s.I) s.base c
        (candidate s.hm (independence_ok s.I) s.base c u)).map
        (candidate s.hm (independence_ok s.I) s.base c)).getD c := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.foldr_cons,List.find?_cons,ih]
    cases h : wins (independence s.I) s.base c
      (candidate s.hm (independence_ok s.I) s.base c u) <;> simp [offer,h]

lemma advance_eq (s : Instance) (c : s.Columns) :
    s.advance c = (axes s.I s.p s.order).foldr
      (fun j a => s.sweep c j true (s.sweep c j false a)) c := by
  rw [advance,pivot,←s.first_offer]
  simp only [trials,List.foldr_flatMap,List.foldr_cons,List.foldr_nil,List.foldr_map,sweep]

lemma forward (s : Instance) (n : ℕ) (c : s.Columns) :
    search s.hm (independence_ok s.I) s.base (n+1) c =
      s.advance (search s.hm (independence_ok s.I) s.base n c) := by
  induction n generalizing c with
  | zero =>
    rw [search,search]
    unfold advance
    cases pivot s.hm (independence_ok s.I) s.base c <;> rfl
  | succ n ih =>
    simp only [search]
    cases e : pivot s.hm (independence_ok s.I) s.base c with
    | none => simp [advance,e]
    | some a => exact ih a

end Instance
end
end BasisSampling.Program.Tape

-- ConditionProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include v h hx

lemma offer (a k : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val))
    (b : Bool) (u : StoredColumns (fun i => (s i).oracle) L x d) :
    StoredColumns (fun i => (s i).oracle) L x (fun i =>
      (s i).offer (c i) (a i,b,k i) (d i)) := by
  have t := v.trial h hx a k ha hk b
  apply (Computes.choose (v.better h hx t) hx t u).congr
  intro i
  simp only [Instance.offer,apply_ite (columnsWord (s i))]

lemma sweep (a : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    (b : Bool) (u : StoredColumns (fun i => (s i).oracle) L x d) :
    StoredColumns (fun i => (s i).oracle) L x (fun i =>
      (s i).sweep (c i) (a i) b (d i)) := by
  apply u.scan h hx (fun i k t => (s i).offer (c i) (a i,b,k) t)
  intro κ p k r w hw hi hk hr
  exact (v.pull p hi).offer (hi.seq (h.reindex p)) hw _ k ((ha.reindex p).after hi) hk b hr

lemma advance :
    StoredColumns (fun i => (s i).oracle) L x (fun i => (s i).advance (c i)) := by
  simp only [Instance.advance_eq]
  apply v.scan h hx
  intro κ p j r w hw hi hj hr
  have e := hi.seq (h.reindex p)
  have f := v.pull p hi
  exact f.sweep e hw j hj true (f.sweep e hw j hj false hr)

end StoredColumns

theorem Computes.conditioning
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    StoredColumns (fun i => (s i).oracle) L x (fun i => (s i).basisFrame) := by
  let a := fun i j => search (s i).hm (independence_ok (s i).I) (s i).base j (Polar.initial (s i).base)
  apply (h.iterations hx).succ.forNat hx (fun i j => columnsWord (s i) (a i j))
  · exact h.seedColumns hx
  · intro κ p j _
    exact columns_size (c:=fun i => a (p i) (j i))
      ((h.dim hx).short.reindex p) ((h.dimensionOf hx).short.reindex p)
  · intro κ p j hj w hw hi hc hs
    have t : StoredColumns (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => a (p i) (j i)) := hs
    apply Computes.congr (t.advance (hi.seq (h.reindex p)) hw)
    intro i
    unfold a
    rw [Instance.forward]

theorem Ordinary.columns (k : ℕ) :
    StoredColumns (fun i : Ordinary k => i.s.oracle) size word (fun i => i.s.basisFrame) :=
  Computes.conditioning (s:=fun i : Ordinary k => i.s) (read k).1 (input_bound k)

theorem Repair.columns :
    StoredColumns (fun i : Repair => i.s.oracle) size word (fun i => i.s.basisFrame) :=
  Computes.conditioning (s:=fun i : Repair => i.s) read.2.1 input_bound
end
end BasisSampling.Program.Tape

-- RationalSum
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}

lemma length_in_rows (u : Bits) (l : List Bits) (hu : u ∈ l) : u.length ≤ (rows l).length := by
  induction l with
  | nil => simp at hu
  | cons v l ih =>
    rw [rows_cons,frame_length]
    rcases List.mem_cons.mp hu with rfl|e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

lemma Table.entry_length {a : ∀ i, Fin (f i) → Bits}
    (_h : Table O L x a) (i : ι) (j : Fin (f i)) :
    (a i j).length ≤ (tab (a i)).length :=
  length_in_rows _ _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

lemma rat_length (q : ℚ) : Fits (ratWord q).length q := by
  rw [ratWord,frame_length,intWord,List.length_cons,bin_len,bin_len]
  constructor
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma rat_short {a : ι → ℚ} (h : Short L b) (ha : ∀ i, Fits (b i) (a i)) :
    Sized L (fun i => ratWord (a i)) :=
  rat_size ((Small.twoPow h).below (fun i => (ha i).num))
    ((Small.twoPow h).below (fun i => (ha i).den))

def ratPrefix {n : ℕ} (a : Fin n → ℚ) (j : ℕ) :=
  ∑ t : Fin n, if t.val < j then a t else 0

lemma rat_step {n : ℕ} (a : Fin n → ℚ) (j : ℕ) (hj : j < n) :
    ratPrefix a (j+1) = ratPrefix a j + a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 0) =
      (if t.val < j then a t else 0) + (if t = k then a t else 0) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [ratPrefix,he,sum_add_distrib]
  simp [k]

lemma rat_fits {n b : ℕ} (a : Fin n → ℚ) (h : ∀ i, Fits b (a i))
    (j : ℕ) : Fits (n*(b+1)) (ratPrefix a j) := by
  have H := Fits.sum univ (fun t : Fin n => if t.val < j then a t else 0)
    (b:=b) (by intro i _; split; exact h i; exact Fits.zero _)
  simpa only [ratPrefix,card_univ,Fintype.card_fin] using H

lemma Table.sumRat {a : ∀ i, Fin (f i) → ℚ}
    (h : Table O L x (fun i j => ratWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Fraction O L x (fun i => ∑ j, a i j) := by
  have hs := hn.short.mul (h.size.add (.const L 1))
  have hh : Computes O L x (fun i => ratWord (ratPrefix (a i) (f i))) := by
    apply hn.forNat hx (fun i j => ratWord (ratPrefix (a i) j))
    · apply (Computes.constant O hx (ratWord 0)).congr
      intro i; simp [ratPrefix]
    · intro κ p j hj
      apply rat_short (hs.reindex p)
      intro t
      exact rat_fits _ (fun k => (rat_length _).mono (h.entry_length _ k)) _
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).fraction
      apply ((hp.fraction.add hv hw).word hw).congr
      intro t; rw [rat_step _ _ (hj t)]
  exact hh.fraction.congr (fun i => by simp [ratPrefix])

lemma Fraction.sum (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i) → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction O L x (fun i => ∑ j, a i j) := by
  apply Table.sumRat _ hx hn
  apply Table.make hx hn
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw
end
end BasisSampling.Program.Tape

-- FormProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}

lemma Natural.rat (h : Natural O L x f) (hx : Sized L x) :
    Fraction O L x (fun i => (f i:ℚ)) :=
  ((h.cast hx).rat hx).congr (by intro i; simp)

lemma Gate.pickRat {a d : ι → ℚ} {t : ι → Bool} (h : Gate O L x t)
    (hx : Sized L x) (u : Fraction O L x a) (v : Fraction O L x d) :
    Fraction O L x (fun i => if t i then a i else d i) := by
  apply Computes.fraction
  apply (Computes.choose h hx (u.word hx) (v.word hx)).congr
  intro i; simp [apply_ite ratWord]

lemma Fraction.abs {a : ι → ℚ} (h : Fraction O L x a) (hx : Sized L x) :
    Fraction O L x (fun i => |a i|) := by
  apply ((h.less (.constant _ hx 0) hx).pickRat hx (h.neg hx) h).congr
  intro i
  simp only [decide_eq_true_eq]
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

def Form (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {m : ι → ℕ}
    (a : ∀ i, Row (m i)) :=
  Fraction O L x (fun i => (a i).bias) ∧
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (m (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => (a (p i)).coef (j i))

namespace Form
lemma pull (h : Form O L x u) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => u (p i)) := by
  refine ⟨h.1.pull p hi,?_⟩
  intro μ q j z hz he hc
  exact h.2 (p ∘ q) j hz (he.seq (hi.reindex q)) hc

lemma scalar {a : ι → ℚ} (h : Fraction O L x a) :
    Form O L x (fun i => Row.scalar (n:=m i) (a i)) := by
  refine ⟨h,?_⟩
  intro κ p j w hw hi hc
  exact Fraction.constant _ hw 0

lemma project (hx : Sized L x) (a : ∀ i, Fin (m i))
    (h : Unary O L x (fun i => (a i).val)) :
    Form O L x (fun i => Row.project (a i)) := by
  refine ⟨Fraction.constant _ hx 0,?_⟩
  intro κ p j w hw hi hc
  have he := ((h.reindex p).after hi).equal hc hw
  apply (he.pickRat hw (.constant _ hw 1) (.constant _ hw 0)).congr
  intro i; simp [Row.project,Fin.val_inj]

lemma plus (h : Form O L x u) (k : Form O L x v) (hx : Sized L x) :
    Form O L x (fun i => (u i).plus (v i)) := by
  refine ⟨h.1.add k.1 hx,?_⟩
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).add (k.2 p j hw hi hc) hw

lemma times (h : Form O L x u) {a : ι → ℚ} (k : Fraction O L x a) (hx : Sized L x) :
    Form O L x (fun i => (u i).times (a i)) := by
  refine ⟨k.mul h.1 hx,?_⟩
  intro κ p j w hw hi hc
  exact (k.pull p hi).mul (h.2 p j hw hi hc) hw

lemma minus (h : Form O L x u) (k : Form O L x v) (hx : Sized L x) :
    Form O L x (fun i => (u i).minus (v i)) :=
  h.plus (k.times (.constant _ hx (-1)) hx) hx
end Form
end
end BasisSampling.Program.Tape

-- AxisForms
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}

lemma Computes.axisSum
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction (fun i => (s i).oracle) L x (fun i => ∑ j, a i j) := by
  have he (i : ι) : (∑ j, a i j) = ∑ j, a i ((s i).layout.symm j) :=
    (Equiv.sum_comp (s i).layout.symm (a i)).symm
  simp_rw [he]
  apply Fraction.sum hx (h.dimensionOf hx)
  intro κ p j w hw hi hc
  exact read p _ hw hi ((hi.seq (h.reindex p)).axisLength hw j hc)

lemma Computes.linear
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex → ℚ) (V : ∀ i, (s i).AxisIndex → Row (m i))
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i)) ∧
      Form (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => V (p i) (j i))) :
    Form (fun i => (s i).oracle) L x (fun i => Row.linear univ (a i) (V i)) := by
  constructor
  · apply h.axisSum hx (fun i j => a i j * (V i j).bias)
    intro κ p j w hw hi hc
    obtain ⟨r,t⟩ := read p j hw hi hc
    exact r.mul t.1 hw
  · intro κ p j w hw hi hc
    apply (hi.seq (h.reindex p)).axisSum hw
      (fun i k => a (p i) k * (V (p i) k).coef (j i))
    intro μ q k z hz hu hk
    obtain ⟨r,t⟩ := read (p ∘ q) k hz (hu.seq (hi.reindex q)) hk
    exact r.mul (t.2 id (fun i => j (q i)) hz (Computes.refl _ hz)
      ((hc.reindex q).after hu)) hz

def AxisForms (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {s : ι → Instance} {m : ι → ℕ} (a : ∀ i, (s i).AxisIndex → Row (m i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))

lemma AxisForms.pull {a : ∀ i, (s i).AxisIndex → Row (m i)}
    (h : AxisForms O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    AxisForms (s:=fun i => s (p i)) (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q j z hz he hc
  exact h (p ∘ q) j hz (he.seq (hi.reindex q)) hc
end
end BasisSampling.Program.Tape

-- CellProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}

lemma Computes.slackFraction
    (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    {S : ∀ i, Subsets (s i).n} (hs : Mask O L x S) :
    Fraction O L x (fun i => querySlack (observed (O i)) (s i).p (S i)) := by
  let a := fun i j => if j ∈ S i then (s i).p j else 0
  have ht : Fraction O L x (fun i => ∑ j, a i j) := by
    apply Fraction.sum hx (h.dim hx)
    intro κ p j w hw hi hc
    have q := (hi.seq (h.reindex p)).entry hw j hc
    apply (((hs.pull p hi).mem hw j hc).pickRat hw q (.constant _ hw 0)).congr
    intro i; simp [a]
  apply (((hs.rank hx).rat hx).sub ht hx).congr
  intro i
  simp [a,querySlack]

lemma Computes.cellValue (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (ht : Positions O L x (fun i => (τ i).val)) (hu : Positions O L x (fun i => (σ i).val))
    (j k : ∀ i, (s i).AxisIndex) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Fraction O L x (fun i => queryCell (observed (O i)) (τ i) (σ i) (j i) (k i)) := by
  have v := h.slackFraction hx (hu.prefixMask hx (h.dim hx) hk)
  exact ((Positions.change (τ:=τ) (σ:=σ) ht hu hx (h.dim hx) j k hj hk).rat hx).mul
    (v.inv hx) hx

lemma StoredColumns.frameValue (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j k : ∀ i, (s i).AxisIndex)
    (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Fraction (fun i => (s i).oracle) L x (fun i =>
      queryFrame (independence (s i).I) (s i).base (c i) (j i) (k i)) := by
  have u := v.lookup h hx k hk
  exact h.cellValue (τ:=fun i => (s i).base) (σ:=fun i => (c i (k i)).1) hx
    (h.orderPositions hx) u.left.positions j (fun i => (c i (k i)).2) hj u.right

lemma Unary.radius (h : Unary O L x f) (hx : Sized L x) :
    Fraction O L x (fun i => width (f i)) := by
  have a := (h.binary hx).rat hx
  have b := (Fraction.constant O hx 8).mul (a.mul a hx) hx
  apply ((Fraction.constant O hx 1).div b hx).congr
  intro i; simp [width,pow_two]

lemma Form.offset (h : Unary O L x f) (hx : Sized L x)
    (a : ∀ i, Fin (m i)) (ha : Unary O L x (fun i => (a i).val)) (t : Bool) :
    Form O L x (fun i => Minimize.offset (f i) t (a i)) := by
  have r := h.radius hx
  have u := (Fraction.constant O hx 2).mul r hx
  have v := ((Fraction.constant O hx (if t then 2 else -2)).mul r hx).sub r hx
  exact ((Form.project hx a ha).times u hx).plus (Form.scalar v) hx
end
end BasisSampling.Program.Tape

-- IntervalProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}

lemma Form.choose {t : ι → Bool} (h : Gate O L x t) (hx : Sized L x)
    (a : Form O L x u) (d : Form O L x v) :
    Form O L x (fun i => if t i then u i else v i) := by
  constructor
  · apply (h.pickRat hx a.1 d.1).congr
    intro i; by_cases e : t i = true <;> simp [e]
  · intro κ p j w hw hi hc
    have r : Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => t (p i)) :=
      hi.seq (Computes.reindex h p)
    apply (r.pickRat hw (a.2 p j hw hi hc) (d.2 p j hw hi hc)).congr
    intro i; by_cases e : t (p i) = true <;> simp [e]

def beforeIndex {d : ℕ} (i : Fin d) : Fin d := ⟨i.val-1,by omega⟩

lemma prior {d : ℕ} (i : Fin d) (h : (Iio i).Nonempty) :
    (Iio i).max' h = beforeIndex i := by
  have hh : (Iio i).max' h < i := mem_Iio.mp (max'_mem _ _)
  have he : beforeIndex i < i := by change i.val-1 < i.val; omega
  apply le_antisymm _ (le_max' _ _ (mem_Iio.mpr he))
  change ((Iio i).max' h).val ≤ i.val-1
  omega

lemma spacing_formula {d : ℕ} (t : Fin d → ℕ) (j : Fin d) :
    Spacings.interval (fun k => twin d (.inl k)) t j =
      (Row.project (twin d (.inl (Tuple.sort t j)))).minus
        (if 0 < j.val then Row.project (twin d (.inl (Tuple.sort t (beforeIndex j))))
         else Row.scalar 0) := by
  unfold Spacings.interval
  dsimp only [Spacings.projection]
  split
  · rename_i h
    have hj : 0 < j.val := by simpa [←card_pos] using h
    rw [if_pos hj,prior j h]
  · rename_i h
    have hj : ¬0 < j.val := by simpa [←card_pos] using h
    rw [if_neg hj]

lemma Form.interval (hx : Sized L x) (hd : Unary O L x f)
    (t : ∀ i, Fin (f i) → ℕ) (hs : Comparable O L x t)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Form O L x (fun i => Spacings.interval (fun k => twin (f i) (.inl k)) (t i) (j i)) := by
  have h : Positions O L x (fun i => (Tuple.sort (t i)).symm) := by
    intro κ p a w hw hi hc
    exact Comparable.sort (a:=t) hs hd p a hw hi hc
  have r (k : ∀ i, Fin (f i)) (hk : Unary O L x (fun i => (k i).val)) :
      Form O L x (fun i => Row.project (twin (f i) (.inl (Tuple.sort (t i) (k i))))) := by
    apply Form.project hx
    exact h.inverse hx hd k hk
  have pos : Gate O L x (fun i => decide (0 < (j i).val)) :=
    (Unary.constant O hx 0).lt hj hx
  have u := r (fun i => beforeIndex (j i)) (hj.sub (.constant _ hx 1) hx)
  simp_rw [spacing_formula]
  have z := Form.choose pos hx u (Form.scalar (Fraction.constant O hx 0))
  simp only [decide_eq_true_eq] at z
  exact (r j hj).minus z hx
end
end BasisSampling.Program.Tape

-- ProposalProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}

lemma Comparable.pull {α : ι → Type} [∀ i, LinearOrder (α i)]
    {a : ∀ i, Fin (f i) → α i} (h : Comparable O L x a)
    (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Comparable (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q j k z hz hu hj hk
  exact h (p ∘ q) j k hz (hu.seq (hi.reindex q)) hj hk

lemma Computes.proposalRow
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hu : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (t : ∀ i, Fin (s i).dim → ℕ) (ht : Comparable (fun i => (s i).oracle) L x t)
    (side : Bool) (a : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Form (fun i => (s i).oracle) L x (fun i =>
      propose (independence (s i).I) (s i).base (σ i) (c i)
        (s i).layout (twin (s i).dim) side (t i) (a i)) := by
  unfold propose
  apply Form.plus _ _ hx
  · apply h.linear hx
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have k := e.axisRank hw j hc
    refine ⟨?_,?_⟩
    · exact e.cellValue (τ:=fun i => (s (p i)).base) (σ:=fun i => σ (p i))
        hw (e.orderPositions hw) (hu.pull p hi) (fun i => a (p i)) j
        ((ha.reindex p).after hi) hc
    · exact Form.interval hw (e.dimensionOf hw) (fun i => t (p i))
        (ht.pull p hi) (fun i => (s (p i)).layout (j i)) k
  · apply h.linear hx
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have k := e.axisRank hw j hc
    refine ⟨(hv.pull p hi).frameValue e hw (fun i => a (p i)) j ((ha.reindex p).after hi) hc,?_⟩
    apply Form.offset (e.budgetN hw) hw
    exact (e.dimensionOf hw).add k hw

theorem Computes.proposalForms
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (_hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hu : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (t : ∀ i, Fin (s i).dim → ℕ) (ht : Comparable (fun i => (s i).oracle) L x t)
    (side : Bool) :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i =>
      propose (independence (s i).I) (s i).base (σ i) (c i)
        (s i).layout (twin (s i).dim) side (t i)) := by
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).proposalRow (σ:=fun i => σ (p i)) hw (hv.pull p hi)
    (hu.pull p hi) (fun i => t (p i)) (ht.pull p hi) side j hc
end
end BasisSampling.Program.Tape

-- ClassifierProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : AxisForms (fun i => (s i).oracle) L x V)
include h hx hv

lemma scoreForm (a : ∀ i, Fin (s i).n) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Form (fun i => (s i).oracle) L x (fun i => scoreRow (s i).base (V i) (a i)) := by
  unfold scoreRow
  apply h.linear hx
  intro κ p j w hw hi hc
  refine ⟨?_,hv p j hw hi hc⟩
  have e := hi.seq (h.reindex p)
  have he := e.orderPositions hw id (fun i => a (p i)) hw (Computes.refl _ hw)
    ((ha.reindex p).after hi)
  have lt : Gate (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => decide (((s (p i)).base.val (a (p i))).val < (j i).val)) := he.lt hc hw
  apply (lt.pickRat hw (.constant _ hw 1) (.constant _ hw 0)).congr
  intro i; simp

lemma rebaseForm (hs : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Form (fun i => (s i).oracle) L x (fun i =>
      Row.linear univ (changeQ (σ i) (s i).base (a i)) (V i)) := by
  apply h.linear hx
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have q := Positions.change (τ:=fun i => σ (p i)) (σ:=fun i => (s (p i)).base)
    (hs.pull p hi) (e.orderPositions hw) hw (e.dim hw)
    (fun i => a (p i)) j ((ha.reindex p).after hi) hc
  exact ⟨q.rat hw,hv p j hw hi hc⟩

lemma capForm (hs : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val)) :
    Form (fun i => (s i).oracle) L x (fun i =>
      cap (independence (s i).I) (s i).base (σ i) (V i)) := by
  unfold cap
  apply Form.minus (Form.scalar (.constant _ hx 1)) _ hx
  apply h.linear hx
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have u : Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => (σ (p i)).val) := by
    intro μ q a z hz hu hk
    exact hs (p ∘ q) a hz (hu.seq (hi.reindex q)) hk
  exact ⟨e.slackFraction hw (u.prefixMask hw (e.dim hw) hc),
    e.rebaseForm (σ:=fun i => σ (p i)) (V:=fun i => V (p i)) hw (hv.pull p hi) u j hc⟩
end Computes
end
end BasisSampling.Program.Tape

-- GridComparison
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

def Digits (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {m b : ι → ℕ}
    (a : ∀ i, Grid (m i) (b i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (m (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => (a (p i) (j i)).val)

lemma Digits.pull (h : Digits O L x D) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Digits (fun i => O (p i)) (fun i => L (p i)) w (fun i => D (p i)) := by
  intro μ q j z hz he hc
  exact h (p ∘ q) j hz (he.seq (hi.reindex q)) hc

lemma Digits.rest {a : ∀ i, Grid (m i + 1) (b i)} (h : Digits O L x a) :
    Digits O L x (fun i => a i ∘ Fin.succ) := by
  intro κ p j w hw hi hc
  exact h p (fun i => (j i).succ) hw hi hc.succ

def Verdict (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (a : ι → Option Bool) :=
  Gate O L x (fun i => (a i).isSome) ∧ Gate O L x (fun i => (a i).getD false)

lemma Form.value (h : Form O L x u) (hx : Sized L x) (hm : Unary O L x m)
    (hb : Natural O L x b) (hd : Digits O L x D) :
    Fraction O L x (fun i => Binary.score (u i) (D i)) := by
  apply Fraction.add ((hb.rat hx).mul h.1 hx) _ hx
  apply Fraction.sum hx hm
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).mul ((hd p j hw hi hc).rat hw) hw

lemma Form.variation (h : Form O L x u) (hx : Sized L x) (hm : Unary O L x m) :
    Fraction O L x (fun i => Binary.variation (u i)) := by
  apply Fraction.sum hx hm
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).abs hw

theorem Form.compare (h : Form O L x u) (hx : Sized L x) (hm : Unary O L x m)
    (hb : Natural O L x b) (hd : Digits O L x D) :
    Verdict O L x (fun i => Binary.test (u i) (D i)) := by
  have a := h.value hx hm hb hd
  have r := h.variation hx hm
  have z := Fraction.constant O hx 0
  have ready : Gate O L x (fun i => !(decide (ambiguous (u i) (D i)))) := by
    apply ((z.less r hx).two (r.less (a.abs hx) hx) hx (fun p q => !(p && !q))).cong
    intro i
    simp [ambiguous,←not_lt]
  constructor
  · apply ready.cong
    intro i
    by_cases w : ambiguous (u i) (D i) <;> simp [Binary.test,w]
  · apply (ready.two (a.less z hx) hx (fun p q => p && !q)).cong
    intro i
    by_cases w : ambiguous (u i) (D i) <;> simp [Binary.test,w,←not_lt]

lemma Digits.half {a : ∀ i, Grid (m i + 1) (b i)} (h : Digits O L x a)
    (hx : Sized L x) (hm : Unary O L x m) (hb : Natural O L x b) :
    Verdict O L x (fun i => Plan.half (a i)) := by
  have q := Form.project hx (fun i => (0 : Fin (m i+1))) (Unary.constant O hx 0)
  exact (q.minus (Form.scalar (Fraction.constant O hx (1/2))) hx).compare hx hm.succ hb h
end
end BasisSampling.Program.Tape

-- BatchVerdict
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma readTests_full {n b : ℕ} {α : Type} [DecidableEq α] (v : α → Row n)
    (x : Grid n b) (l : List α) (a : α → Bool) :
    readTests v x l a =
      if ∀ j ∈ l, (Binary.test (v j) x).isSome = true then
        some (fun j => if j ∈ l then (Binary.test (v j) x).getD false else a j)
      else none := by
  induction l generalizing a with
  | nil => simp [readTests]
  | cons j l ih =>
    rw [readTests]
    cases h : Binary.test (v j) x with
    | none => simp [h]
    | some b =>
      rw [Option.bind_some,ih]
      by_cases good : ∀ i ∈ l, (Binary.test (v i) x).isSome = true
      · rw [if_pos good,if_pos (List.forall_mem_cons.mpr ⟨by simp [h],good⟩)]
        congr 1
        funext i
        by_cases e : i = j
        · subst i; simp [h]
        simp [e,Function.update_of_ne]
      · simp [good]

open scoped Classical in
def allReady {n b d : ℕ} (a : Fin d → Row n) (x : Grid n b) :=
  ∀ i j, (Binary.test (difference a (i,j)) x).isSome = true

def batchRanks {n b d : ℕ} (a : Fin d → Row n) (x : Grid n b) :=
  ranks (fun k => (Binary.test (difference a k) x).getD false)

lemma read_all {n b d : ℕ} (a : Fin d → Row n) (x : Grid n b) :
    readRanks a x = if allReady a x then some (batchRanks a x) else none := by
  rw [readRanks,readTests_full]
  have he : (∀ j ∈ pairs (Fin d), (Binary.test (difference a j) x).isSome = true) ↔ allReady a x :=
    ⟨fun h i j => h (i,j) (mem_pairs _),fun h ⟨i,j⟩ _ => h i j⟩
  by_cases h : allReady a x
  · rw [if_pos (he.mpr h),if_pos h]
    simp only [mem_pairs,if_true,Option.map_some,batchRanks]
  · rw [if_neg (mt he.mp h),if_neg h]; rfl

lemma Gate.allFin (hx : Sized L x) (hn : Unary O L x f) (P : ∀ i, Fin (f i) → Prop)
    (body : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => decide (P (p i) (j i)))) :
    Gate O L x (fun i => decide (∀ j, P i j)) := by
  let S := fun i => univ.filter (fun j => ¬P i j)
  have he : Mask O L x S := by
    apply hn.vector hx (fun i j => decide (j ∈ S i))
    intro κ p j w hw hi hc
    apply ((body p j hw hi hc).map (!·)).cong
    intro i; simp [S]
  apply ((he.any hx).map (!·)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [S,Finset.Nonempty]
end
end BasisSampling.Program.Tape

-- BatchProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}
variable {a : ∀ i, Fin (f i) → Row (m i)}

def Batch (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f m : ι → ℕ} (a : ∀ i, Fin (f i) → Row (m i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))

namespace Batch

lemma pull (h : Batch O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Batch (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q j z hz he hc
  exact h (p ∘ q) j hz (he.seq (hi.reindex q)) hc

variable (h : Batch O L x a) (hx : Sized L x) (hm : Unary O L x m)
    (hf : Unary O L x f) (hb : Natural O L x b) (hd : Digits O L x D)

include h hx hm hb hd in
lemma pair (j k : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Verdict O L x (fun i => Binary.test (difference (a i) (j i,k i)) (D i)) := by
  have v := h id k hx (Computes.refl _ hx) hk
  have u := h id j hx (Computes.refl _ hx) hj
  exact (v.minus u hx).compare hx hm hb hd

include h hx hm hf hb hd in
theorem ready : Gate O L x (fun i => decide (allReady (a i) (D i))) := by
  unfold allReady
  refine Gate.cong (Gate.allFin hx hf
    (fun i j => ∀ k, (Binary.test (difference (a i) (j,k)) (D i)).isSome = true) ?_)
    (by intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq])
  intro κ p j w hw hi hc
  refine Gate.cong (Gate.allFin hw ((hf.reindex p).after hi)
    (fun i k => (Binary.test (difference (a (p i)) (j i,k)) (D (p i))).isSome = true) ?_)
    (by intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq])
  intro μ q k z hz hu hk
  have e := hu.seq (hi.reindex q)
  have he := Batch.pair (a:=fun i => a (p (q i))) (D:=fun i => D (p (q i))) (h.pull (p ∘ q) e) hz ((hm.reindex (p ∘ q)).after e)
    ((hb.reindex (p ∘ q)).after e) (hd.pull (p ∘ q) e)
    (fun i => j (q i)) k ((hc.reindex q).after hu) hk
  apply he.1.cong
  intro i; simp

include h hx hm hf hb hd in
lemma rank (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Unary O L x (fun i => batchRanks (a i) (D i) (j i)) := by
  let S := fun i => univ.filter (fun k =>
    (Binary.test (difference (a i) (j i,k)) (D i)).getD false = false)
  have he : Mask O L x S := by
    apply hf.vector hx (fun i k => decide (k ∈ S i))
    intro κ p k w hw hi hc
    have r := Batch.pair (a:=fun i => a (p i)) (D:=fun i => D (p i)) (h.pull p hi) hw ((hm.reindex p).after hi)
      ((hb.reindex p).after hi) (hd.pull p hi)
      (fun i => j (p i)) k ((hj.reindex p).after hi) hc
    apply (r.2.map (!·)).cong
    intro i; simp [S]
  exact he.cardinal hx

include h hm hf hb hd in
lemma ordering : Comparable O L x (fun i => batchRanks (a i) (D i)) := by
  intro κ p j k w hw hi hj hk
  have q := Batch.rank (a:=fun i => a (p i)) (D:=fun i => D (p i)) (h.pull p hi) hw ((hm.reindex p).after hi) ((hf.reindex p).after hi)
    ((hb.reindex p).after hi) (hd.pull p hi)
  exact (q j hj).lt (q k hk) hw
end Batch
end
end BasisSampling.Program.Tape

-- OptionOrder
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

def optionWord (s : Instance) (t : Option s.Perm) :=
  t.isSome :: permutationWord (t.getD s.base).val

def ResultOrder (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {s : ι → Instance} (t : ∀ i, Option (s i).Perm) :=
  Computes O L x (fun i => optionWord (s i) (t i))

namespace ResultOrder
variable {t r : ∀ i, Option (s i).Perm}

lemma success (h : ResultOrder O L x t) :
    Gate O L x (fun i => (t i).isSome) := Computes.head h

lemma contents (h : ResultOrder O L x t) :
    Positions O L x (fun i => ((t i).getD (s i).base).val) := by
  intro κ p j w hw hi hc
  exact (Computes.uncons h).positions p j hw hi hc

lemma pull (h : ResultOrder O L x t) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    ResultOrder (s:=fun i => s (p i)) (fun i => O (p i)) (fun i => L (p i)) w (fun i => t (p i)) :=
  hi.seq (Computes.reindex h p)

lemma present (hx : Sized L x) (hn : Unary O L x (fun i => (s i).n))
    (σ : ∀ i, (s i).Perm) (h : Positions O L x (fun i => (σ i).val)) :
    ResultOrder (s:=s) O L x (fun i => some (σ i)) :=
  (h.word hx hn).cons true

lemma absent (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun _ => none) :=
  (Positions.word (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx)).cons false

lemma choose {q : ι → Bool} (k : Gate O L x q) (hx : Sized L x)
    (u : ResultOrder O L x t) (v : ResultOrder O L x r) :
    ResultOrder (s:=s) O L x (fun i => if q i then t i else r i) := by
  apply (Computes.choose k hx u v).congr
  intro i
  simp [apply_ite (optionWord (s i))]

lemma congr (h : ResultOrder O L x t) (e : ∀ i, t i = r i) : ResultOrder O L x r :=
  (funext e : t = r) ▸ h

lemma bound (hn : Short L (fun i => (s i).n)) (t : ∀ i, Option (s i).Perm) :
    Sized L (fun i => optionWord (s i) (t i)) :=
  Short.add (permutation_size (σ:=fun i => ((t i).getD (s i).base).val) hn) (.const _ 1)

lemma proceed {a : ι → Option Bool} (k : Verdict (fun i => (s i).oracle) L x a)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (u : ResultOrder (fun i => (s i).oracle) L x t) (v : ResultOrder (fun i => (s i).oracle) L x r) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x
      (fun i => (a i).bind (fun b => if b then t i else r i)) := by
  apply (choose k.1 hx (choose k.2 hx u v) (absent h hx)).congr
  intro i
  cases a i with
  | none => rfl
  | some b => cases b <;> rfl
end ResultOrder
end
end BasisSampling.Program.Tape

-- SelectProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma Computes.tilePositions
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, Fin (s i).n → ℕ) (u : Comparable (fun i => (s i).oracle) L x a) :
    Positions (fun i => (s i).oracle) L x (fun i =>
      (orderedTile (s i).hm (independence_ok (s i).I) (s i).p (s i).order (a i)).val) := by
  apply h.byBlocks hx (fun i j => OrderDual.toDual (a i j))
  intro κ p j k w hw hi hj hk
  exact u p k j hw hi hk hj

lemma Computes.scoreBatch
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hv : AxisForms (fun i => (s i).oracle) L x V) :
    Batch (fun i => (s i).oracle) L x (fun i => scoreRow (s i).base (V i)) := by
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).scoreForm (V:=fun i => V (p i)) hw (hv.pull p hi) j hc

lemma select_formula (s : Instance) (i : s.Perm) {m b : ℕ} (v : s.AxisIndex → Row m)
    (x : Grid m b) :
    let a := scoreRow s.base v
    let j := orderedTile s.hm (independence_ok s.I) s.p s.order (batchRanks a x)
    selectAt s.hm (independence_ok s.I) s.base i v x =
      if allReady a x then
        (Binary.test (cap (independence s.I) s.base j v) x).bind
          (fun t => if t then some j else some i)
      else none := by
  dsimp only
  rw [selectAt,read_all]
  split
  · rw [Option.bind_some]
    dsimp only
    cases Binary.test _ _ with
    | none => rfl
    | some b => cases b <;> rfl
  · rfl

theorem Computes.selectOrder
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : AxisForms (fun i => (s i).oracle) L x V)
    (hs : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (hm : Unary (fun i => (s i).oracle) L x m)
    (hb : Natural (fun i => (s i).oracle) L x b)
    (hd : Digits (fun i => (s i).oracle) L x D) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      selectAt (s i).hm (independence_ok (s i).I) (s i).base (σ i) (V i) (D i)) := by
  let a := fun i => scoreRow (s i).base (V i)
  let t := fun i => batchRanks (a i) (D i)
  let j := fun i => orderedTile (s i).hm (independence_ok (s i).I) (s i).p (s i).order (t i)
  have f : Batch (fun i => (s i).oracle) L x a := by
    intro κ p k w hw hi hc
    exact h.scoreBatch (V:=V) hv p k hw hi hc
  have g := f.ready (D:=D) hx hm (h.dim hx) hb hd
  have hj : Positions (fun i => (s i).oracle) L x (fun i => (j i).val) := by
    intro κ p k w hw hi hc
    exact h.tilePositions hx t (f.ordering (D:=D) hm (h.dim hx) hb hd) p k hw hi hc
  have u := (h.capForm (V:=V) (σ:=j) hx hv hj).compare hx hm hb hd
  have r := ResultOrder.proceed u h hx (ResultOrder.present hx (h.dim hx) j hj)
    (ResultOrder.present hx (h.dim hx) σ hs)
  apply (ResultOrder.choose g hx r (ResultOrder.absent h hx)).congr
  intro i
  rw [select_formula (s i)]
  simp only [decide_eq_true_eq]
  rfl
end
end BasisSampling.Program.Tape

-- StepProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma Computes.doubleDimension
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary (fun i => (s i).oracle) L x (fun i => 2 * (s i).dim) :=
  (Unary.constant _ hx 2).mul (h.dimensionOf hx) hx

lemma initialBatch (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (f : ι → ℕ) :
    Batch O L x (fun i => firstBatch (twin (f i))) := by
  intro κ p j w hw hi hc
  exact Form.project hw (fun i => twin (f (p i)) (.inl (j i))) hc

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hu : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (hb : Natural (fun i => (s i).oracle) L x b)
include h hx hv hu hb

lemma moveOrder {Y : ∀ i, Grid (2*(s i).dim) (b i)}
    (hd : Digits (fun i => (s i).oracle) L x Y) (side : Bool) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      moveAt (s i).hm (independence_ok (s i).I) (s i).base (σ i) (c i)
        (s i).layout side (Y i)) := by
  let a := fun i => firstBatch (twin (s i).dim)
  let t := fun i => batchRanks (a i) (Y i)
  have f : Batch (fun i => (s i).oracle) L x a := by
    intro κ p j w hw hi hc
    exact initialBatch (fun i => (s i).oracle) L x (fun i => (s i).dim) p j hw hi hc
  have n := h.doubleDimension hx
  have d := h.dimensionOf hx
  have g := f.ready (D:=Y) hx n d hb hd
  let V := fun i => propose (independence (s i).I) (s i).base (σ i) (c i)
      (s i).layout (twin (s i).dim) side (t i)
  have z : AxisForms (s:=s) (fun i => (s i).oracle) L x V := by
    intro κ p j w hw hi hc
    exact h.proposalForms (σ:=σ) hx hv hu t (f.ordering (D:=Y) n d hb hd) side p j hw hi hc
  have q := h.selectOrder (σ:=σ) (V:=V) (D:=Y) hx z hu n hb hd
  apply (ResultOrder.choose g hx q (ResultOrder.absent h hx)).congr
  intro i
  unfold Minimize.moveAt
  simp only [decide_eq_true_eq]
  erw [read_all (a i) (Y i)]
  by_cases r : allReady (a i) (Y i)
  · rw [if_pos r,if_pos r]; rfl
  · rw [if_neg r,if_neg r]; rfl

theorem stepOrder {Y : ∀ i, Grid (2*(s i).dim+1+1) (b i)}
    (hd : Digits (fun i => (s i).oracle) L x Y) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      stepAt (s i).hm (independence_ok (s i).I) (s i).base (c i)
        (s i).layout (σ i) (Y i)) := by
  have n := h.doubleDimension hx
  let Z := fun i => Y i ∘ Fin.succ
  let W := fun i => Z i ∘ Fin.succ
  have z : Digits (fun i => (s i).oracle) L x Z := by
    intro κ p j w hw hi hc
    exact hd p (fun i => (j i).succ) hw hi hc.succ
  have r : Digits (fun i => (s i).oracle) L x W := by
    intro κ p j w hw hi hc
    exact z p (fun i => (j i).succ) hw hi hc.succ
  have u := h.moveOrder (Y:=W) (σ:=σ) hx hv hu hb r
  have g := ResultOrder.proceed (z.half hx n hb) h hx (u true) (u false)
  have e := ResultOrder.present hx (h.dim hx) σ hu
  apply (ResultOrder.proceed (hd.half hx n.succ hb) h hx e g).congr
  intro i
  unfold stepAt
  congr 1
  funext stay
  cases stay with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,if_false]
    congr 1
    funext d
    cases d <;> rfl
end Computes
end
end BasisSampling.Program.Tape

-- ReadDigits
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}
open _root_.BasisSampling.Program.Stream

def digitAt (z : Bits) (m j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if z[k*m+j]?.getD false then 1 else 0) + 2 * digitAt z m j k

lemma digit_bound (z : Bits) (m j k : ℕ) : digitAt z m j k < 2^k := by
  induction k with
  | zero => simp [digitAt]
  | succ k ih =>
    rw [digitAt,pow_succ]
    split <;> omega

lemma digit_append (z y : Bits) (m j k : ℕ) (hj : j < m) (hk : k*m ≤ z.length) :
    digitAt (z++y) m j k = digitAt z m j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    simp only [digitAt,List.getElem?_append_left (show k*m+j < z.length from by omega),ih (by omega)]

lemma decoded_digit {m : ℕ} (j : Fin m) (k : ℕ) (x : Prefix m k) :
    digitAt (history k x) m j.val k = (x j).val := by
  induction k with
  | zero => simp [digitAt]
  | succ k ih =>
    obtain ⟨⟨a,r⟩,rfl⟩ := (refineGrid m (2^k)).surjective x
    change digitAt (history (k+1) (child a r)) _ _ _ = (child a r j).val
    rw [history_next,digitAt,child_digit,digit_append _ _ _ _ _ j.isLt (history_length _).ge,ih]
    rw [List.getElem?_append_right (by rw [history_length]; omega),history_length,
      Nat.add_sub_cancel_left]
    have hr : (if unpackBit (r j) then 1 else 0) = (r j).val := by
      unfold unpackBit
      split <;> simp_all only [decide_eq_true_eq]
      omega
    simp [bitRow,j.isLt,hr]

lemma Unary.exponential (h : Unary O L x f) (hx : Sized L x) :
    Natural O L x (fun i => 2^(f i)) := by
  apply h.forValue hx (fun _ n => 2^n) _ (Small.twoPow h.short)
  · intro i j hj; exact Nat.pow_le_pow_right (by decide) hj
  · intro κ p j hj w hw hi hc hv
    apply (hv.add hv hw).congr
    intro i; simp [pow_succ,Nat.mul_two]
  · exact (Unary.constant O hx 1).binary hx

lemma Computes.digit (h : Computes O L x z) (hx : Sized L x)
    (hm : Unary O L x m) (hj : Unary O L x f) (hk : Unary O L x g) :
    Natural O L x (fun i => digitAt (z i) (m i) (f i) (g i)) := by
  apply hk.forValue hx (fun i k => digitAt (z i) (m i) (f i) k)
    ((Unary.constant O hx 0).binary hx) (Small.twoPow hk.short)
  · intro i k ht
    exact (digit_bound _ _ _ _).le.trans (Nat.pow_le_pow_right (by decide) ht)
  · intro κ p j ht w hw hi hc hv
    have pos := (hc.mul ((hm.reindex p).after hi) hw).add ((hj.reindex p).after hi) hw
    have r := (hi.seq (h.reindex p)).bitAt pos hw
    have b := Gate.pickNat r hw ((Unary.constant _ hw 1).binary hw) ((Unary.constant _ hw 0).binary hw)
    apply (b.add (hv.add hv hw) hw).congr
    intro i; simp [digitAt,two_mul]

lemma Computes.digits {d : ∀ i, Prefix (m i) (f i)}
    (h : Computes O L x (fun i => history (f i) (d i)))
    (hm : Unary O L x m) (hf : Unary O L x f) :
    Digits O L x d := by
  intro κ p j w hw hi hc
  apply ((hi.seq (h.reindex p)).digit hw ((hm.reindex p).after hi) hc ((hf.reindex p).after hi)).congr
  intro i
  exact decoded_digit _ _ _
end
end BasisSampling.Program.Tape

-- ReadLayout
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma Computes.capacity (h : Computes O L x y) (hx : Sized L x) (k : ℕ) :
    Unary O L x (fun i => Stream.capacity k (y i).length) :=
  (h.length hx).succ.succ.pow hx (2*k)

lemma Computes.precision (h : Computes O L x y) (hx : Sized L x) :
    Unary O L x (fun i => precise (y i)) :=
  (h.length hx).succ.succ.pow hx 3

lemma Computes.walkCount
    (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => stepsNeeded (s i).p (precise (s i).input)) := by
  have n := h.budgetN hx
  have d := (Unary.constant O hx 65536).mul (n.pow hx 3) hx
  have w := (Unary.constant O hx 4).mul (n.pow hx 2) hx
  have u := (Unary.constant O hx 2).mul (w.add (h.precision hx) hx).succ hx
  exact u.mul (d.pow hx 2) hx

namespace Ordinary
lemma width (k : ℕ) : Unary (fun i : Ordinary k => i.s.oracle) size word
    (fun i => Stream.capacity k i.s.input.length) :=
  (read k).1.capacity (input_bound k) k

lemma resolution (k : ℕ) :
    Unary (fun i : Ordinary k => i.s.oracle) size word (fun i => i.l+1) := by
  have w := input_bound k
  have t := ((read k).2.length w).binary w
  have v := t.div ((width k).binary w) w
  have a : Natural (fun i : Ordinary k => i.s.oracle) size word (fun i => i.l+1) := by
    apply v.congr
    intro i
    rw [Stream.history_length,Nat.mul_div_cancel]
    unfold Stream.capacity
    positivity
  apply Computes.smallNat a w
  exact (Short.arg size).below (fun i => by unfold size; omega)

lemma grid (k : ℕ) :
    Digits (fun i : Ordinary k => i.s.oracle) size word (fun i => i.digits) := by
  intro κ p j w hw hi hc
  exact (read k).2.digits (d:=fun i => i.digits) (width k) (resolution k) p j hw hi hc

end Ordinary
end
end BasisSampling.Program.Tape

-- WalkPrefix
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

def window {m b : ℕ} (a : Grid m b) (hb : 0 < b) (l n : ℕ) : Grid n b :=
  fun i => if h : l+i.val < m then a ⟨l+i.val,h⟩ else ⟨0,hb⟩

lemma Digits.windowOf (h : Digits O L x D) (hb : ∀ i, 0 < b i) (hl : Unary O L x f)
    (bound : ∀ i, f i + g i ≤ m i) :
    Digits O L x (fun i => window (D i) (hb i) (f i) (g i)) := by
  intro κ p j w hw hi hc
  have he (i : κ) : f (p i)+(j i).val < m (p i) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (j i).isLt _) (bound _)
  let a := fun i => (⟨f (p i)+(j i).val,he i⟩ : Fin (m (p i)))
  have ha := ((hl.reindex p).after hi).add hc hw
  apply (h p a hw hi ha).congr
  intro i
  simp [window,he,a]

lemma window_step {α : Type} {m n b : ℕ} (a : Grid m b)
    (hb : 0 < b) (g : α → Grid n b → Option α) (r : α) (j : ℕ) :
    successive g r (j+1) (window a hb 0 (n*(j+1))) =
      (successive g r j (window a hb 0 (n*j))).bind
        (fun i => g i (window a hb (n*j) n)) := by
  rw [successive]
  let e := finSumFinEquiv.trans (finCongr (Nat.mul_succ n j).symm)
  have he : (fun k => window a hb 0 (n*(j+1)) (e (.inl k))) = window a hb 0 (n*j) := rfl
  have hr : (fun k => window a hb 0 (n*(j+1)) (e (.inr k))) = window a hb (n*j) n := by
    funext k
    unfold window
    have hh : (e (.inr k)).val = n*j+k.val := rfl
    simp only [Nat.zero_add,hh]
  rw [he,hr]

namespace Instance
abbrev block (s : Instance) := 2*s.dim+1+1

def walkPrefix (s : Instance) (c : s.Columns) {m b : ℕ} (a : Grid m b)
    (hb : 0 < b) (j : ℕ) :=
  successive (stepAt s.hm (independence_ok s.I) s.base c s.layout) s.base j
    (window a hb 0 (s.block*j))

lemma walkPrefix_step (s : Instance) (c : s.Columns) {m b : ℕ} (a : Grid m b)
    (hb : 0 < b) (j : ℕ) :
    s.walkPrefix c a hb (j+1) = (s.walkPrefix c a hb j).bind
      (fun r => stepAt s.hm (independence_ok s.I) s.base c s.layout r
        (window a hb (s.block*j) s.block)) := by
  exact window_step a hb (stepAt s.hm (independence_ok s.I) s.base c s.layout) s.base j

lemma walkPrefix_eq (s : Instance) {k : ℕ} (hk : Stream.Holds k)
    (l : ℕ) (D : Prefix (Stream.capacity k s.input.length) l) :
    s.walkPrefix s.basisFrame D (by positivity) (stepsNeeded s.p (precise s.input)) =
      s.path hk l D := by
  unfold path runPath walkPrefix
  congr 1
  funext j
  have he := lt_of_lt_of_le j.isLt (s.slots hk)
  simp [window,he]
  rfl

end Instance
end
end BasisSampling.Program.Tape

-- OutputMasks
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma masks_step {n : ℕ} (a : Order n) (j : ℕ) (hj : j < n) :
    masks a (n-(j+1)) (j+1) =
      setBits {a.symm ⟨n-(j+1),by omega⟩} ++ masks a (n-j) j := by
  rw [masks,dif_pos (show n-(j+1) < n by omega),show n-(j+1)+1 = n-j by omega]

lemma Positions.output {a : ∀ i, Order (f i)} (h : Positions O L x a)
    (hx : Sized L x) (hn : Unary O L x f) :
    Computes O L x (fun i => masks (a i) 0 (f i)) := by
  have e : Computes O L x (fun i => masks (a i) (f i-f i) (f i)) := by
    apply hn.forNat hx (fun i j => masks (a i) (f i-j) j)
    · exact Computes.constant O hx []
    · intro κ p j hj
      apply ((hn.short.mul hn.short).reindex p).below
      intro i
      rw [length_masks _ (by have := hj i; omega)]
      exact Nat.mul_le_mul_right _ (hj i)
    · intro κ p j hj w hw hi hc hs
      let k := fun i => (⟨f (p i)-(j i+1),by have := hj i; omega⟩ : Fin (f (p i)))
      have n := (hn.reindex p).after hi
      have hk := n.sub hc.succ hw
      have hu := Positions.inverse (σ:=fun i => a (p i)) (h.pull p hi) hw n k hk
      have z := (Mask.empty n hw).put hw (fun i => (a (p i)).symm (k i)) hu
      apply (Computes.append z hs hw).congr
      intro i; rw [masks_step _ _ (hj i)]; rfl
  exact e.congr (by intro i; rw [Nat.sub_self])

lemma Computes.reportWord (h : Computes O L x y) (k : Computes O L x z)
    (hx : Sized L x) (t : Bool) :
    Computes O L x (fun i => report t (y i) (z i)) :=
  ((h.reverse hx).pair k hx).cons t

lemma ResultOrder.answerWord {r : ∀ i, Option (s i).Perm} (h : ResultOrder O L x r)
    (hx : Sized L x) (hn : Unary O L x (fun i => (s i).n))
    (hm : Unary O L x m) (hp : Computes O L x y) :
    Computes O L x (fun i => (answer (y i) (m i) (r i)).bits) := by
  have t := Positions.output (a:=fun i => ((r i).getD (s i).base).val) h.contents hx hn
  have u := t.reportWord (Mask.empty hn hx) hx false
  have v := Computes.reportWord hm hp hx true
  apply (Computes.choose h.success hx u v).congr
  intro i
  cases r i <;> rfl
end
end BasisSampling.Program.Tape

-- WalkExecution
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma ResultOrder.extend {r : ∀ i, Option (s i).Perm}
    (ht : ResultOrder (fun i => (s i).oracle) L x r)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hb : Natural (fun i => (s i).oracle) L x b)
    {Y : ∀ i, Grid (s i).block (b i)} (hd : Digits (fun i => (s i).oracle) L x Y) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      (r i).bind (fun a => stepAt (s i).hm (independence_ok (s i).I) (s i).base
        (c i) (s i).layout a (Y i))) := by
  let a := fun i => (r i).getD (s i).base
  have t := h.stepOrder (Y:=Y) (σ:=a) hx hv ht.contents hb hd
  apply (ResultOrder.choose ht.success hx t (ResultOrder.absent h hx)).congr
  intro i
  unfold a
  cases r i <;> rfl

theorem Computes.walkUntil
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hb : Natural (fun i => (s i).oracle) L x b)
    (hd : Digits (fun i => (s i).oracle) L x D) (pos : ∀ i, 0 < b i)
    (ht : Unary (fun i => (s i).oracle) L x f) (room : ∀ i, (s i).block * f i ≤ m i) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x
      (fun i => (s i).walkPrefix (c i) (D i) (pos i) (f i)) := by
  let r := fun i j => (s i).walkPrefix (c i) (D i) (pos i) j
  apply ht.forNat hx (fun i j => optionWord (s i) (r i j))
  · exact ResultOrder.present hx (h.dim hx) (fun i => (s i).base) (h.orderPositions hx)
  · intro κ p j hj
    exact ResultOrder.bound ((h.dim hx).short.reindex p) (fun i => r (p i) (j i))
  · intro κ p j hj w hw hi hc hs
    have e := hi.seq (h.reindex p)
    have z := (e.doubleDimension hw).succ.succ.mul hc hw
    have hh (i : κ) : (s (p i)).block*j i + (s (p i)).block ≤ m (p i) := by
      rw [←Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ (hj i)).trans (room _)
    have y : Digits (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => window (D (p i)) (pos (p i)) ((s (p i)).block * j i) (s (p i)).block) := by
      intro μ q a v hv hu ha
      exact Digits.windowOf (D:=fun i => D (p i)) (g:=fun i => (s (p i)).block)
        (hd.pull p hi) (fun i => pos (p i)) z hh q a hv hu ha
    have u : ResultOrder (s:=fun i => s (p i)) (fun i => (s (p i)).oracle)
        (fun i => L (p i)) w (fun i => r (p i) (j i)) := hs
    apply ResultOrder.congr (u.extend (Y:=fun i => window (D (p i)) (pos (p i))
      ((s (p i)).block * j i) (s (p i)).block) e hw (hv.pull p hi) ((hb.reindex p).after hi) y)
    intro i
    exact (Instance.walkPrefix_step _ _ _ _ _).symm
end
end BasisSampling.Program.Tape

-- OrdinaryProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

namespace Ordinary
variable {k : ℕ}

theorem run (hk : Stream.Holds k) :
    ResultOrder (s:=fun i : Ordinary k => i.s) (fun i => i.s.oracle) size word
      (fun i => i.s.path hk (i.l+1) i.digits) := by
  let s := fun i : Ordinary k => i.s
  have hx := input_bound k
  have h := (read k).1
  have e := (resolution k).exponential hx
  have t := h.walkCount hx
  have u := h.walkUntil (s:=s) (c:=fun i => i.s.basisFrame) (D:=fun i => i.digits)
    hx (columns k) e (grid k) (fun _ => by positivity) t (fun i => i.s.slots hk)
  exact u.congr (fun i => i.s.walkPrefix_eq hk _ _)

theorem task (hk : Stream.Holds k) : Task hk :=
  (run hk).answerWord (input_bound k) ((read k).1.dim (input_bound k))
    (width k) (Computes.refl _ (input_bound k))

end Ordinary

theorem sufficient_repair (h : Repair.Task) : Atlas500.GroupC.TCS2861 :=
  sufficient (fun _ hk => Ordinary.task hk) h
end
end BasisSampling.Program.Tape

-- OrderIndices
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Natural.power (h : Natural O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i ^ g i) := by
  have he := Small.twoPow (Short.mul h.small k.short)
  apply k.forValue hx (fun i j => f i ^ j) _ he
  · intro i j hj
    have le := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=f i)).le j
    rw [←pow_mul] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj))
  · intro κ p j hj w hw hi hc hv
    exact (hv.times ((h.reindex p).after hi) hw).congr (by intro i; rw [pow_succ])
  · exact Natural.const O hx 1

def Instance.allowance (s : Instance) := 2^((s.input.length+2)^2)
abbrev Instance.slotsCount (s : Instance) := s.n^s.n
abbrev Instance.Index (s : Instance) := Fin s.slotsCount

lemma Instance.slotsBound (s : Instance) : s.slotsCount ≤ s.allowance := by
  have h : s.n ≤ s.input.length+2 := (Rare.dimension_le s.p).trans (Nat.le_add_right _ _)
  have he := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s.n)).le s.n
  rw [←pow_mul,←sq] at he
  exact he.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _))

lemma Computes.numberOfSlots
    (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance)) :
    Unary O L x (fun i => (s i).slotsCount) := by
  have n := h.dim hx
  exact Computes.smallNat ((n.binary hx).power n hx) hx (hs.below (fun i => (s i).slotsBound))

lemma Unary.unpackDigit {j : ∀ i, Fin (f i)} {k : ∀ i, Fin (g i ^ f i)}
    (hn : Unary O L x g) (hx : Sized L x)
    (hj : Unary O L x (fun i => (j i).val)) (hk : Natural O L x (fun i => (k i).val)) :
    Unary O L x (fun i => (finFunctionFinEquiv.symm (k i) (j i)).val) := by
  have b := hn.binary hx
  have t := (hk.div (b.power hj hx) hx).mod b hx
  apply Computes.smallNat _ hx (hn.short.below (fun i => (finFunctionFinEquiv.symm (k i) (j i)).isLt.le))
  exact t

lemma Gate.implies {a b : ι → Bool} (h : Gate O L x a) (k : Gate O L x b) (hx : Sized L x) :
    Gate O L x (fun i => !a i || b i) := h.two k hx (fun l r => !l || r)
end
end BasisSampling.Program.Tape

-- IndexValidation
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Instance
variable (s : Instance)

def decoded (j : s.Index) := tryOrder s.hm (independence_ok s.I) s.p s.order j

def arranged (j : s.Index) :=
  sortKey s.hm (independence_ok s.I) s.p s.order (finFunctionFinEquiv.symm j)

lemma section_eq (a : s.Perm) (i : Fin s.n) :
    sectionNumber s i = sectionOf s.fixedCuts (a.val i).val := by
  rw [sectionNumber,cuts_eq s.hm (independence_ok s.I)]
  unfold sectionOf
  congr 1
  ext k
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro hk
  have he : (a.val i).val < k ↔ (s.order i).val < k := by
    rw [←mem_pre,←mem_pre,a.property k hk]
  exact ⟨fun h => le_of_not_gt (fun z => h.not_gt (he.mp z)),
    fun h => le_of_not_gt (fun z => h.not_gt (he.mpr z))⟩

lemma sorted_number (a : s.Perm) : s.arranged (number a) = a := by
  let key := fun i => toLex (sectionNumber s i,a.val i)
  have he : StrictMono (key ∘ a.val.symm) := by
    intro i j hij
    simp only [Function.comp_apply,key,s.section_eq a,Equiv.apply_symm_apply,Prod.Lex.toLex_lt_toLex]
    have h : sectionOf s.fixedCuts i.val ≤ sectionOf s.fixedCuts j.val := by
      exact card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (mem_filter.mp hx).2.trans (Fin.le_def.mp hij.le)⟩)
    exact h.eq_or_lt.elim (fun h => .inr ⟨h,hij⟩) Or.inl
  have hs : a.val.symm = Tuple.sort key :=
    Tuple.eq_sort_iff.mpr ⟨he.monotone,fun i j h e => ((he h).ne e).elim⟩
  apply Subtype.ext
  unfold arranged number
  rw [Equiv.symm_apply_apply]
  change (Tuple.sort key).symm = _
  rw [←hs,Equiv.symm_symm]

lemma decoded_number (a : s.Perm) : s.decoded (number a) = some a :=
  recover_order s.hm (independence_ok s.I) a

lemma number_decoded (j : s.Index) {a : s.Perm} (h : s.decoded j = some a) :
    number a = j := order_number s.hm (independence_ok s.I) h

lemma decoded_eq (j : s.Index) :
    s.decoded j =
      if ∀ k, ((s.arranged j).val k).val = (finFunctionFinEquiv.symm j k).val
      then some (s.arranged j) else none := by
  split
  · rename_i h
    have r : number (s.arranged j) = j := by
      unfold number
      rw [←Equiv.eq_symm_apply]
      exact funext (fun k => Fin.ext (h k))
    exact (congrArg s.decoded r.symm).trans (s.decoded_number _)
  · rename_i h
    cases e : s.decoded j with
    | none => rfl
    | some a =>
      have he := s.number_decoded j e
      exfalso
      apply h
      rw [←he,s.sorted_number,number,Equiv.symm_apply_apply]
      intro k; rfl
end Instance
end
end BasisSampling.Program.Tape

-- EnumerateProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Positions.same (hx : Sized L x) (hn : Unary O L x (fun i => (s i).n))
    (σ τ : ∀ i, (s i).Perm)
    (h : Positions O L x (fun i => (σ i).val)) (k : Positions O L x (fun i => (τ i).val)) :
    Gate O L x (fun i => decide (σ i = τ i)) := by
  refine Gate.cong (Gate.allFin hx hn
    (fun i j => ((σ i).val j).val = ((τ i).val j).val) ?_) ?_
  · intro κ p j w hw hi hc
    apply ((h p j hw hi hc).equal (k p j hw hi hc) hw).cong
    intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun he => Subtype.ext (Equiv.ext (fun j => Fin.ext (he j))),fun he j => by rw [he]⟩

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, (s i).Index) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
include h hx hj

lemma arrangement :
    Positions (fun i => (s i).oracle) L x (fun i => ((s i).arranged (j i)).val) := by
  apply h.byBlocks hx (fun i => finFunctionFinEquiv.symm (j i))
  intro κ p a b w hw hi ha hb
  have n := (hi.seq (h.reindex p)).dim hw
  have u := ((hj.reindex p).after hi).binary hw
  have x := n.unpackDigit (j:=a) (k:=fun i => j (p i)) hw ha u
  have y := n.unpackDigit (j:=b) (k:=fun i => j (p i)) hw hb u
  exact x.lt y hw

theorem decodeIndex :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i => (s i).decoded (j i)) := by
  let a := fun i => (s i).arranged (j i)
  let P := fun i k => ((a i).val k).val = (finFunctionFinEquiv.symm (j i) k).val
  have g : Gate (fun i => (s i).oracle) L x (fun i => decide (∀ k, P i k)) := by
    refine Gate.cong (Gate.allFin hx (h.dim hx) P ?_) (by intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq])
    intro κ p k w hw hi hc
    have n := (hi.seq (h.reindex p)).dim hw
    have u := ((hj.reindex p).after hi).binary hw
    apply ((h.arrangement hx j hj p k hw hi hc).equal
      (n.unpackDigit (j:=k) (k:=fun i => j (p i)) hw hc u) hw).cong
    intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl
  have t := ResultOrder.present hx (h.dim hx) a (h.arrangement hx j hj)
  apply (ResultOrder.choose g hx t (ResultOrder.absent h hx)).congr
  intro i
  rw [Instance.decoded_eq]
  simp only [decide_eq_true_eq]
  rfl
end Computes
end
end BasisSampling.Program.Tape

-- FiniteAggregate
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Natural.aggregate (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i) → ℕ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Natural O L x (fun i => ∑ j, a i j) ∧ Natural O L x (fun i => ∏ j, a i j) := by
  have t : Table O L x (fun i j => intWord (a i j)) := by
    apply Table.make hx hn
    intro κ p j w hw hi hc
    exact ((read p j hw hi hc).cast hw).word hw
  constructor
  · apply ((t.sumInt hx hn).pos hx).congr
    intro i; rw [←Nat.cast_sum,Int.toNat_natCast]
  · apply ((t.prodInt hx hn).pos hx).congr
    intro i; rw [←Nat.cast_prod,Int.toNat_natCast]

namespace Instance
variable (s : Instance)

def atIndex (j : s.Index) := (s.decoded j).getD s.base

lemma atNumber (a : s.Perm) : s.atIndex (number a) = a := by
  rw [atIndex,s.decoded_number]; rfl

lemma indexFromOrder (j : s.Index) (h : (s.decoded j).isSome) : number (s.atIndex j) = j := by
  apply s.number_decoded j
  unfold atIndex
  cases e : s.decoded j with
  | none => simp [e] at h
  | some a => rfl

@[to_additive]
lemma prodIndices {α : Type} [CommMonoid α] (a : s.Perm → α) :
    (∏ j : s.Index, if (s.decoded j).isSome then a (s.atIndex j) else 1) = ∏ j, a j := by
  rw [←prod_filter]
  apply prod_bij (fun j _ => s.atIndex j)
  · intro j hj; exact mem_univ _
  · intro j hj k hk he
    calc
      j = number (s.atIndex j) := (s.indexFromOrder j (mem_filter.mp hj).2).symm
      _ = number (s.atIndex k) := congrArg number he
      _ = k := s.indexFromOrder k (mem_filter.mp hk).2
  · intro j _
    exact ⟨number j,by simp [s.decoded_number],s.atNumber j⟩
  · intro j _; rfl
end Instance
end
end BasisSampling.Program.Tape

-- OrderSums
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include h hx hs

lemma orderSum (a : ∀ i, (s i).Perm → ℕ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).Perm) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Natural (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Natural (fun i => (s i).oracle) L x (fun i => ∑ j, a i j) := by
  let f := fun i j => if ((s i).decoded j).isSome then a i ((s i).atIndex j) else 0
  have r : Natural (fun i => (s i).oracle) L x (fun i => ∑ j, f i j) := by
    refine (Natural.aggregate hx (h.numberOfSlots hx hs) f ?_).1
    intro κ p j w hw hi hc
    have e := (hi.seq (h.reindex p)).decodeIndex hw j hc
    have t := read p (fun i => (s (p i)).atIndex (j i)) hw hi e.contents
    exact e.success.pickNat hw t (Natural.const _ hw 0)
  exact r.congr (fun i => (s i).sumIndices (a i))

lemma orderProduct (a : ∀ i, (s i).Perm → ℕ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).Perm) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Natural (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Natural (fun i => (s i).oracle) L x (fun i => ∏ j, a i j) := by
  let f := fun i j => if ((s i).decoded j).isSome then a i ((s i).atIndex j) else 1
  have r : Natural (fun i => (s i).oracle) L x (fun i => ∏ j, f i j) := by
    refine (Natural.aggregate hx (h.numberOfSlots hx hs) f ?_).2
    intro κ p j w hw hi hc
    have e := (hi.seq (h.reindex p)).decodeIndex hw j hc
    have t := read p (fun i => (s (p i)).atIndex (j i)) hw hi e.contents
    exact e.success.pickNat hw t (Natural.const _ hw 1)
  exact r.congr (fun i => (s i).prodIndices (a i))

lemma orderRat (a : ∀ i, (s i).Perm → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).Perm) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction (fun i => (s i).oracle) L x (fun i => ∑ j, a i j) := by
  let f := fun i j => if ((s i).decoded j).isSome then a i ((s i).atIndex j) else 0
  have r : Fraction (fun i => (s i).oracle) L x (fun i => ∑ j, f i j) := by
    apply Fraction.sum hx (h.numberOfSlots hx hs) f
    intro κ p j w hw hi hc
    have e := (hi.seq (h.reindex p)).decodeIndex hw j hc
    have t := read p (fun i => (s (p i)).atIndex (j i)) hw hi e.contents
    exact e.success.pickRat hw t (Fraction.constant _ hw 0)
  exact r.congr (fun i => (s i).sumIndices (a i))

lemma address (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => (number (a i)).val) := by
  apply (h.numberOfSlots hx hs).locate hx (fun i => number (a i))
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have f := e.decodeIndex hw j hc
  have eq := Positions.same hw (e.dim hw) (fun i => (s (p i)).atIndex (j i))
    (fun i => a (p i)) f.contents (ha.pull p hi)
  apply (f.success.two eq hw (· && ·)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨he,hj⟩
    rw [←hj]
    exact ((s (p i)).indexFromOrder (j i) he).symm
  · intro he
    rw [he,Instance.decoded_number,Instance.atNumber]
    simp
end Computes
end
end BasisSampling.Program.Tape

-- TargetProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Instance.zprod_eq (s : Instance) (a : s.Perm) :
    zprod a = ∏ j : Fin s.dim, scaled s.I s.p (pre a.val (s.layout.symm j).val) := by
  let f := fun j : s.AxisIndex => scaled s.I s.p (pre a.val j.val)
  change zprod a = ∏ j, f (s.layout.symm j)
  rw [Equiv.prod_comp s.layout.symm f]
  exact (prod_attach s.active (fun k => scaled s.I s.p (pre a.val k))).symm

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h hx

lemma scaledSlack {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Natural (fun i => (s i).oracle) L x (fun i => scaled (s i).I (s i).p (S i)) := by
  apply ((h.slack hx hs).pos hx).congr
  intro i
  have he : (slackZ (independence (s i).I) (s i).p (S i):ℝ) =
      (scaled (s i).I (s i).p (S i):ℝ) := by
    rw [slackZ_eq (s i).hm (independence_ok (s i).I),scaled_exact (s i).hm (s i).hp]
  have hi : slackZ (independence (s i).I) (s i).p (S i) =
      (scaled (s i).I (s i).p (S i):ℤ) := by exact_mod_cast he
  exact (congrArg Int.toNat hi).trans (Int.toNat_natCast _)

lemma denominatorProduct (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => zprod (a i)) := by
  let v := fun i j => scaled (s i).I (s i).p (pre (a i).val ((s i).layout.symm j).val)
  have he : Natural (fun i => (s i).oracle) L x (fun i => ∏ j, v i j) := by
    refine (Natural.aggregate hx (h.dimensionOf hx) v ?_).2
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have hs := Positions.prefixMask (σ:=fun i => (a (p i)).val)
      (ha.pull p hi) hw (e.dim hw) (e.axisLength hw j hc)
    exact e.scaledSlack hw hs
  exact he.congr (fun i => ((s i).zprod_eq (a i)).symm)

lemma omitFactor (hs : Short L (fun i => (s i).allowance))
    (a : ∀ i, (s i).Perm) (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => exceptOne zprod (a i)) := by
  have hu : Natural (fun i => (s i).oracle) L x (fun i => ∏ j : (s i).Perm, zprod j) := by
    apply h.orderProduct hx hs (fun _ => zprod)
    intro κ p j w hw hi hc
    exact (hi.seq (h.reindex p)).denominatorProduct hw j hc
  apply (hu.div (h.denominatorProduct hx a ha) hx).congr
  intro i
  rw [←omit_prod zprod (a i),Nat.mul_div_cancel_left _ (zprod_pos (s i).hm (s i).hp (s i).chain _)]

lemma totalTarget (hs : Short L (fun i => (s i).allowance)) :
    Natural (fun i => (s i).oracle) L x (fun i => targetMass (s i).I (s i).p (s i).order) := by
  apply h.orderSum hx hs (fun _ => exceptOne zprod)
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).omitFactor hw (hs.reindex p) j hc

end Computes
end
end BasisSampling.Program.Tape

-- TransitionCounts
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact

def Instance.rate (s : Instance) (i j : s.Perm) :=
  fractions s.hm s.hp s.chain s.base s.basisFrame s.good.1 (i,j)

lemma Instance.denominator_eq (s : Instance) :
    (∏ i : s.Perm, ∏ j : s.Perm, (s.rate i j).den) = s.transition.B := by
  let f := fractions s.hm s.hp s.chain s.base s.basisFrame s.good.1
  exact (Fintype.prod_prod_type (fun z => (f z).den)).symm

def Rates (s : ι → Instance) (L : ι → ℕ) (x : ι → Bits) :=
  ∀ {κ : Type} (p : κ → ι) (a b : ∀ t, (s (p t)).Perm) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
    Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (a i).val) →
    Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (b i).val) →
    Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => (s (p i)).rate (a i) (b i))

namespace Rates
variable (r : Rates s L x)
include r

lemma pull (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i))) :
    Rates (fun i => s (p i)) (fun i => L (p i)) w := by
  intro μ q a b z hz he ha hb
  exact r (p ∘ q) a b hz (he.seq (hi.reindex q)) ha hb

lemma common (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hx : Sized L x) (hs : Short L (fun i => (s i).allowance)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).transition.B) := by
  have he : Natural (fun i => (s i).oracle) L x
      (fun i => ∏ a : (s i).Perm, ∏ b : (s i).Perm, ((s i).rate a b).den) := by
    apply h.orderProduct hx hs
    intro κ p a w hw hi ha
    apply (hi.seq (h.reindex p)).orderProduct hw (hs.reindex p)
    intro μ q b z hz hu hb
    exact (r (p ∘ q) (fun i => a (q i)) b hz (hu.seq (hi.reindex q)) (ha.pull q hu) hb).2
  exact he.congr (fun i => (s i).denominator_eq)

lemma numerator (hx : Sized L x)
    (hd : Natural (fun i => (s i).oracle) L x (fun i => (s i).transition.B))
    (a b : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hb : Positions (fun i => (s i).oracle) L x (fun i => (b i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).transition.w (a i) (b i)) := by
  have u := r id a b hx (Computes.refl _ hx) ha hb
  exact (u.1.pos hx).times (hd.div u.2 hx) hx

end Rates
end
end BasisSampling.Program.Tape

-- TallyStorage
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Instance
variable (s : Instance)
def tally (t : ℕ) := walkCounts s.transition.B s.transition.w seed t
def tallyWord (t : ℕ) := tab (fun j => bin (s.tally t (s.atIndex j)))
def rounds := stepsNeeded s.p (precise s.input)
def normalizer := (2*s.transition.B)^s.rounds

lemma tallyBound (t : ℕ) (ht : t ≤ s.rounds) (a : s.Perm) :
    s.tally t a ≤ s.normalizer := by
  have v : records seed 1 (BitsDraw.initial (I:=s.I) (p:=s.p) (r:=s.order)) := by
    intro i; simp [BitsDraw.initial]
  have z := walk_counts s.transition.counts v t
  have hh := records_le z (Walk.iter_law s.transition.flow (init_law s.I s.p s.order) t) a
  rw [one_mul] at hh
  exact hh.trans (Nat.pow_le_pow_right (by have := s.transition.positive; positivity) ht)
end Instance

lemma tallySize (hs : Short L (fun i => (s i).allowance))
    (hn : Small L (fun i => (s i).normalizer)) (hf : ∀ i, f i ≤ (s i).rounds) :
    Sized L (fun i => (s i).tallyWord (f i)) := by
  apply tab_size (b:=fun i j => bin ((s i).tally (f i) ((s i).atIndex j)))
    (hs.below (fun i => (s i).slotsBound))
  intro κ p j
  exact ((hn.reindex p).below (fun i => (s (p i)).tallyBound _ (hf _) _)).sized

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include h hx hs

lemma tallyGet (t : Computes (fun i => (s i).oracle) L x (fun i => (s i).tallyWord (f i)))
    (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).tally (f i) (a i)) := by
  apply (Table.read (a:=fun i j => bin ((s i).tally (f i) ((s i).atIndex j)))
    t hx (fun i => number (a i)) (h.address hx hs a ha)).congr
  intro i
  rw [Instance.atNumber]

lemma tallyStart :
    Computes (fun i => (s i).oracle) L x (fun i => (s i).tallyWord 0) := by
  apply Table.make (a:=fun i j => bin ((s i).tally 0 ((s i).atIndex j))) hx
    (h.numberOfSlots hx hs)
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have f := e.decodeIndex hw j hc
  have eq := Positions.same hw (e.dim hw) (fun i => (s (p i)).atIndex (j i))
    (fun i => (s (p i)).base) f.contents (e.orderPositions hw)
  apply Computes.congr (eq.pickNat hw (Natural.const _ hw 1) (Natural.const _ hw 0))
  intro i
  by_cases hu : (s (p i)).atIndex (j i) = (s (p i)).base <;>
    (unfold Instance.base at hu; simp [Instance.tally,walkCounts,BitsDraw.seed,Instance.base,hu])
end Computes
end
end BasisSampling.Program.Tape

-- TallyProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Rates
variable (r : Rates s L x)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include r h hx hs

lemma normalizer :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).normalizer) :=
  ((Natural.const _ hx 2).times (r.common h hx hs) hx).power (h.walkCount hx) hx

lemma nextTally (t : Computes (fun i => (s i).oracle) L x (fun i => (s i).tallyWord (f i)))
    (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).tally (f i+1) (a i)) := by
  have B := r.common h hx hs
  have u := h.tallyGet hx hs t a ha
  have v : Natural (fun i => (s i).oracle) L x
      (fun i => ∑ j : (s i).Perm, (s i).transition.w j (a i) * (s i).tally (f i) j) := by
    apply h.orderSum hx hs
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have z := e.tallyGet (f:=fun i => f (p i)) hw (hs.reindex p) (hi.seq (t.reindex p)) j hc
    have q := Rates.numerator (s:=fun i => s (p i)) (r.pull p hi) hw
      ((B.reindex p).after hi) j (fun i => a (p i)) hc (ha.pull p hi)
    exact q.times z hw
  exact (B.times u hx).add v hx

theorem tallyRun : Computes (fun i => (s i).oracle) L x
    (fun i => (s i).tallyWord (s i).rounds) := by
  apply (h.walkCount hx).forNat hx (fun i j => (s i).tallyWord j)
  · exact h.tallyStart hx hs
  · intro κ p j hj
    exact tallySize (hs.reindex p) ((r.normalizer h hx hs).small.reindex p) hj
  · intro κ p j hj w hw hi hc ht
    have e := hi.seq (h.reindex p)
    apply Table.make (a:=fun i k => bin ((s (p i)).tally (j i+1) ((s (p i)).atIndex k)))
      hw (e.numberOfSlots hw (hs.reindex p))
    intro μ q k z hz hu hk
    have hi' := hu.seq (hi.reindex q)
    have e' := hu.seq (e.reindex q)
    have t := e'.decodeIndex hz k hk
    exact Rates.nextTally (s:=fun i => s (p (q i))) (f:=fun i => j (q i))
      (r.pull (p ∘ q) hi') e' hz (hs.reindex (p ∘ q)) (hu.seq (ht.reindex q))
      (fun i => (s (p (q i))).atIndex (k i)) t.contents

end Rates
end
end BasisSampling.Program.Tape

-- TrialWeights
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Natural.ceiling (u : Natural O L x f) (hx : Sized L x) :
    Unary O L x (fun i => Nat.clog 2 (f i)) := by
  let A := fun i => range (Nat.clog 2 (f i))
  have hs : ∀ i, A i ⊆ range ((f i).log2+1) :=
    fun i => range_mono (Nat.clog_le_of_le_pow Nat.lt_log2_self.le)
  have he : Unary O L x (fun i => (A i).card) := by
    apply (u.width hx).filtered hx A hs
    intro κ p j w hw hi hc
    apply ((hc.exponential hw).less ((u.reindex p).after hi) hw).cong
    intro i
    simp [A,Nat.lt_clog_iff_pow_lt (show 1 < 2 by decide)]
  exact he.congr (fun _ => card_range _)

lemma Instance.totalSize (s : Instance) :
    s.repairTable.size = targetMass s.I s.p s.order * s.normalizer := by
  unfold repairTable Chain.table
  rw [size_asTable]
  simp only [Chain.size,Chain.common,one_mul,normalizer,rounds]

namespace Rates
variable (r : Rates s L x)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include r h hx hs

lemma size :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).repairTable.size) :=
  ((h.totalTarget hx hs).times (r.normalizer h hx hs) hx).congr
    (fun i => (s i).totalSize.symm)

theorem bits :
    Unary (fun i => (s i).oracle) L x (fun i => (s i).repairTable.bits) :=
  (r.size h hx hs).ceiling hx

theorem weight (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).repairTable.w (a i)) := by
  have P := (h.precision hx).exponential hx
  have D := r.normalizer h hx hs
  have M := h.totalTarget hx hs
  have u := h.omitFactor hx hs a ha
  have v := h.tallyGet (f:=fun i => (s i).rounds) hx hs (r.tallyRun h hx hs) a ha
  have left := (P.times D hx).times u hx
  have right := ((P.sub (Natural.const _ hx 1) hx).times M hx).times v hx
  apply (left.sub right hx).congr
  intro i
  change _ = (s i).transition.weights (precise (s i).input) (a i)
  simp only [Chain.weights,BitsDraw.remaining,Chain.common,one_mul,Instance.normalizer,
    Instance.rounds,Instance.tally]
end Rates
end
end BasisSampling.Program.Tape

-- TrialCode
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

def trialValue (x : Bits) (n : ℕ) :=
  ∑ j : Fin n, (if x[j.val]?.getD false then 1 else 0) * 2^j.val

lemma trial_fresh {n : ℕ} (i : Fin (2^n)) :
    trialValue (Stream.bitRow (Stream.fresh n i)) n = i.val := by
  let a := finFunctionFinEquiv.symm i
  have he (j : Fin n) : (if Stream.unpackBit (a j) then 1 else 0) = (a j).val := by
    unfold Stream.unpackBit
    split <;> simp_all only [decide_eq_true_eq]
    omega
  calc
    _ = ∑ j : Fin n, (a j).val * 2^j.val := by
      apply sum_congr rfl
      intro j _
      change (if (Stream.bitRow a)[j.val]?.getD false then 1 else 0) * 2^j.val = _
      simp [Stream.bitRow,j.isLt,he]
    _ = _ := by rw [←finFunctionFinEquiv_apply]; simp [a]

lemma Computes.trialNumber (h : Computes O L x y) (hx : Sized L x) (hn : Unary O L x f) :
    Natural O L x (fun i => trialValue (y i) (f i)) := by
  refine (Natural.aggregate hx hn (fun i j =>
    (if (y i)[j.val]?.getD false then 1 else 0) * 2^j.val) ?_).1
  intro κ p j w hw hi hc
  have b := (hi.seq (h.reindex p)).bitAt hc hw
  have t := Gate.pickNat b hw (Natural.const _ hw 1) (Natural.const _ hw 0)
  exact t.times (hc.exponential hw) hw

namespace Repair
def trial (u : Repair) := trialValue u.randomness u.s.repairTable.bits
lemma trial_eq (u : Repair) :
    u.value.bind (fun i => Stream.decode u.s.repairTable i.val) =
      if u.value.isSome && decide (u.trial < u.s.repairTable.size) then
        some (u.s.repairTable.select u.trial)
      else none := by
  unfold trial randomness
  cases u.value with
  | none => rfl
  | some i => simp [trial_fresh,Stream.decode]
end Repair
end
end BasisSampling.Program.Tape

-- WeightIntervals
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma pick_append {α : Type} (a : α) (w : α → ℕ) (l : List α) (x : α) (i : ℕ) :
    pick a w (l++[x]) i =
      if (l.map w).sum ≤ i ∧ i < (l.map w).sum + w x then x else pick a w l i := by
  induction l generalizing i with
  | nil => simp [pick]
  | cons y l ih =>
    simp only [List.cons_append,pick]
    simp only [List.map_cons,List.sum_cons]
    by_cases h : i < w y
    · simp [h,show ¬w y + (l.map w).sum ≤ i by omega]
    · rw [if_neg h,if_neg h,ih]
      congr 1
      exact propext (by omega)

lemma increment_sum {α : Type} (a : α) (w : α → ℕ) (u : Option α) :
    (u.toList.map w).sum = if u.isSome then w (u.getD a) else 0 := by
  cases u <;> simp

lemma increment_pick {α : Type} (a : α) (w : α → ℕ) (l : List α) (u : Option α) (i : ℕ) :
    pick a w (l++u.toList) i =
      if (l.map w).sum ≤ i ∧ i < (l.map w).sum + (if u.isSome then w (u.getD a) else 0)
      then u.getD a else pick a w l i := by
  cases u with
  | none => simp [show ¬((l.map w).sum ≤ i ∧ i < (l.map w).sum) by omega]
  | some b => simpa using pick_append a w l b i

namespace Instance
variable (s : Instance)

def segment (k : ℕ) := ((List.finRange s.slotsCount).take k).filterMap s.decoded
def total (k : ℕ) := ((s.segment k).map s.repairTable.w).sum
def chosenAt (i k : ℕ) := pick s.base s.repairTable.w (s.segment k) i
def increment (j : s.Index) :=
  if (s.decoded j).isSome then s.repairTable.w (s.atIndex j) else 0
def scanWord (i k : ℕ) :=
  frame (bin (s.total k)) (permutationWord (s.chosenAt i k).val)

lemma segment_done : s.segment s.slotsCount = s.listing := by
  rw [segment,List.take_of_length_le (List.length_finRange.le)]
  rfl

lemma sumBound (k : ℕ) : s.total k ≤ s.repairTable.size := by
  have he : s.segment k ++ ((List.finRange s.slotsCount).drop k).filterMap s.decoded =
      s.repairTable.xs := by
    rw [segment,←List.filterMap_append,List.take_append_drop]
    rfl
  rw [total,BitsDraw.Table.size,←he,List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

lemma segment_succ (j : s.Index) :
    s.segment (j.val+1) = s.segment j.val ++ (s.decoded j).toList := by
  rw [segment,segment,List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact j.isLt),
    List.filterMap_append,List.getElem_finRange]
  have e : (Fin.cast List.length_finRange
    (⟨j.val,show j.val < (List.finRange s.slotsCount).length by simp⟩ :
      Fin (List.finRange s.slotsCount).length)) = j := Fin.ext rfl
  rw [e]
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases s.decoded j <;> rfl

lemma total_succ (j : s.Index) : s.total (j.val+1) = s.total j.val + s.increment j := by
  rw [total,total,segment_succ,List.map_append,List.sum_append,increment,atIndex]
  exact congrArg _ (increment_sum s.base s.repairTable.w (s.decoded j))

lemma chosen_succ (i : ℕ) (j : s.Index) :
    s.chosenAt i (j.val+1) =
      if s.total j.val ≤ i ∧ i < s.total j.val + s.increment j
      then s.atIndex j else s.chosenAt i j.val := by
  rw [chosenAt,chosenAt,segment_succ,increment,atIndex]
  exact increment_pick s.base s.repairTable.w (s.segment j.val) (s.decoded j) i

lemma chosen_final (i : ℕ) : s.chosenAt i s.slotsCount = s.repairTable.select i := by
  rw [chosenAt,segment_done]; rfl

end Instance
end
end BasisSampling.Program.Tape

-- TrialSelection
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Rates
variable (r : Rates s L x)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include r h hx hs

lemma scanStep (v : Natural (fun i => (s i).oracle) L x f)
    (j : ∀ i, (s i).Index) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
    (ht : Computes (fun i => (s i).oracle) L x (fun i => (s i).scanWord (f i) (j i).val)) :
    Computes (fun i => (s i).oracle) L x (fun i => (s i).scanWord (f i) ((j i).val+1)) := by
  let a := fun i => (s i).atIndex (j i)
  have he := h.decodeIndex hx j hj
  have t := r.weight h hx hs a he.contents
  have w := he.success.pickNat hx t (Natural.const _ hx 0)
  have old : Natural (fun i => (s i).oracle) L x (fun i => (s i).total (j i).val) := ht.left
  have u := old.add w hx
  have flag := (v.less old hx).two (v.less u hx) hx (fun l h => !l && h)
  have p := Positions.word (σ:=fun i => (a i).val) he.contents hx (h.dim hx)
  apply (Computes.pair u (Computes.choose flag hx p ht.right) hx).congr
  intro i
  rw [Instance.scanWord,Instance.total_succ,Instance.chosen_succ]
  let P := (s i).total (j i).val ≤ f i ∧ f i < (s i).total (j i).val + (s i).increment (j i)
  have e : (!decide (f i < (s i).total (j i).val) &&
      decide (f i < (s i).total (j i).val + (s i).increment (j i))) = true ↔ P := by
    simp [P]
  change frame _ (if (!decide (f i < (s i).total (j i).val) &&
    decide (f i < (s i).total (j i).val + (s i).increment (j i))) = true then _ else _) = _
  rw [if_congr e rfl rfl]
  by_cases z : P
  · rw [if_pos z,if_pos z]; rfl
  · rw [if_neg z,if_neg z]; rfl

theorem select (v : Natural (fun i => (s i).oracle) L x f) :
    Positions (fun i => (s i).oracle) L x (fun i => ((s i).repairTable.select (f i)).val) := by
  have ht := (r.size h hx hs).small
  have u : Computes (fun i => (s i).oracle) L x
      (fun i => (s i).scanWord (f i) (s i).slotsCount) := by
    apply (h.numberOfSlots hx hs).forNat hx (fun i j => (s i).scanWord (f i) j)
    · have a := Positions.word (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx)
      exact Computes.pair (Natural.const _ hx 0) a hx
    · intro κ p j hj
      apply sized_frame
      · exact ((ht.reindex p).below (fun i => (s (p i)).sumBound (j i))).sized
      · exact permutation_size ((h.dim hx).short.reindex p)
    · intro κ p j hj w hw hi hc hstate
      exact Rates.scanStep (s:=fun i => s (p i)) (r.pull p hi) (hi.seq (h.reindex p)) hw
        (hs.reindex p) ((v.reindex p).after hi) (fun i => ⟨j i,hj i⟩) hc hstate
  have q : Computes (fun i => (s i).oracle) L x
      (fun i => permutationWord ((s i).repairTable.select (f i)).val) := by
    apply u.right.congr
    intro i
    rw [Instance.chosen_final]
  intro κ p a w hw hi hc
  exact q.positions p a hw hi hc
end Rates
end
end BasisSampling.Program.Tape

-- RepairReduction
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Repair

abbrev source (i : Repair) := i.s

lemma allowance : Short size (fun i => i.s.allowance) := Short.arg size

variable (r : Rates source size word)
include r

theorem bits :
    Unary (fun i : Repair => i.s.oracle) size word (fun i => i.s.repairTable.bits) :=
  r.bits read.2.1 input_bound allowance

lemma valueProgram :
    Natural (fun i : Repair => i.s.oracle) size word trial :=
  read.2.2.trialNumber input_bound (bits r)

theorem task : Task := by
  have hx := input_bound
  have h := read.2.1
  have w := bits r
  have v := valueProgram r
  have d := r.size h hx allowance
  have g := Gate.two read.1 (v.less d hx) hx (· && ·)
  have a := ResultOrder.present hx (h.dim hx)
    (fun i => i.s.repairTable.select i.trial) (r.select h hx allowance v)
  have q := ResultOrder.choose g hx a (ResultOrder.absent h hx)
  have he : ResultOrder (s:=source) (fun i => i.s.oracle) size word
      (fun i => i.value.bind (fun j => Stream.decode i.s.repairTable j.val)) :=
    q.congr (fun i => i.trial_eq.symm)
  exact he.answerWord hx (h.dim hx) w h
end Repair

theorem sufficient_rates (r : Rates Repair.source Repair.size Repair.word) :
    Atlas500.GroupC.TCS2861 := sufficient_repair (Repair.task r)
end
end BasisSampling.Program.Tape

-- MatrixFormula
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute

lemma fraction_power_bound {n : ℕ} {a : ℚ} (h : Fits n a) (k : ℕ) :
    Fits (n*k) (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Fits.one _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma Fraction.power {a : ι → ℚ} (u : Fraction O L x a) (h : Unary O L x f) (hx : Sized L x) :
    Fraction O L x (fun i => (a i)^(f i)) := by
  apply Computes.fraction
  apply h.forNat hx (fun i j => ratWord ((a i)^j))
  · apply (Computes.constant O hx (ratWord 1)).congr
    intro i; simp
  · intro κ p j hj
    have hs := (u.word hx).size
    apply rat_short ((hs.mul h.short).reindex p)
    intro i
    exact (fraction_power_bound (rat_length _) (j i)).mono (Nat.mul_le_mul_left _ (hj i))
  · intro κ p j hj w hw hi hc hv
    apply ((hv.fraction.mul (u.pull p hi) hw).word hw).congr
    intro i; rw [pow_succ]

lemma Unary.cube (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Fraction O L x (fun i => cubeQ (f i) (g i)) :=
  ((Fraction.constant O hx 2).mul (h.radius hx) hx).power k hx

namespace Instance
variable (s : Instance)
def pairLayout : s.AxisIndex ⊕ s.AxisIndex ≃ Fin (2*s.dim) :=
  (Equiv.sumCongr s.layout s.layout).trans (twin s.dim)
def tileVol (a : s.Perm) := volumeOf (tileData s.base s.basisFrame s.layout a)
def jointVol (a b : s.Perm) := volumeOf (pairData s.base s.basisFrame s.pairLayout a b)
def bothWays (a b : s.Perm) := s.jointVol a b + s.jointVol b a

lemma rate_eq (a b : s.Perm) :
    let z := 2 * s.tileVol a * cubeQ (N s.p) s.dim
    s.rate a b = s.bothWays a b / z + if a = b then 1 - (∑ j, s.bothWays a j) / z else 0 := by
  exact (entries_canonical s.base s.basisFrame s.layout s.pairLayout s.hm s.hp s.chain
    s.good.1 s.good.2 a b).symm
end Instance
end
end BasisSampling.Program.Tape

-- VolumeReduction
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute

def TileAlgorithm := ∀ {ι : Type} {s : ι → Instance} {L : ι → ℕ} {x : ι → Bits},
    Computes (fun i => (s i).oracle) L x (fun i => (s i).input) → Sized L x →
    Short L (fun i => (s i).allowance) → ∀ a : ∀ i, (s i).Perm,
    Positions (fun i => (s i).oracle) L x (fun i => (a i).val) →
    Fraction (fun i => (s i).oracle) L x (fun i => (s i).tileVol (a i))

def JointAlgorithm := ∀ {ι : Type} {s : ι → Instance} {L : ι → ℕ} {x : ι → Bits},
    Computes (fun i => (s i).oracle) L x (fun i => (s i).input) → Sized L x →
    Short L (fun i => (s i).allowance) → ∀ a b : ∀ i, (s i).Perm,
    Positions (fun i => (s i).oracle) L x (fun i => (a i).val) →
    Positions (fun i => (s i).oracle) L x (fun i => (b i).val) →
    Fraction (fun i => (s i).oracle) L x (fun i => (s i).jointVol (a i) (b i))

theorem rates_from_volumes (t : TileAlgorithm) (u : JointAlgorithm)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (_hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance)) : Rates s L x := by
  intro κ p a b w hw hi ha hb
  have he := hi.seq (h.reindex p)
  have vs := hs.reindex p
  have v := t he hw vs a ha
  have k := (he.budgetN hw).cube (he.dimensionOf hw) hw
  have z := ((Fraction.constant _ hw 2).mul v hw).mul k hw
  have y := (u he hw vs a b ha hb).add (u he hw vs b a hb ha) hw
  have sum : Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => ∑ j, (s (p i)).bothWays (a i) j) := by
    apply he.orderRat hw vs
    intro μ q c r hr hv hc
    have H := hv.seq (he.reindex q)
    have d : Positions (fun i => (s (p (q i))).oracle) (fun i => L (p (q i))) r
        (fun i => (a (q i)).val) := ha.pull q hv
    have K := vs.reindex q
    exact (u H hr K (fun i => a (q i)) c d hc).add (u H hr K c (fun i => a (q i)) hc d) hr
  have e := Positions.same hw (he.dim hw) a b ha hb
  have diff := (Fraction.constant _ hw 1).sub (sum.div z hw) hw
  apply ((y.div z hw).add (e.pickRat hw diff (Fraction.constant _ hw 0)) hw).congr
  intro i
  rw [Instance.rate_eq]
  by_cases e : a i = b i <;> simp only [decide_eq_true_eq, if_pos, e, Instance.bothWays]

theorem sufficient_volumes (t : TileAlgorithm) (u : JointAlgorithm) :
    Atlas500.GroupC.TCS2861 :=
  sufficient_rates (rates_from_volumes t u Repair.read.2.1 Repair.input_bound Repair.allowance)
end
end BasisSampling.Program.Tape

-- FactorOrder
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def SymmetricLeaf (f : Leaf n) :=
  ∀ (k : ℕ) {a b : Factors n}, a.Perm b → f k a = f k b

lemma symmetric_expand {f : Leaf n} (hf : SymmetricLeaf f) (a : Factors (n+1)) :
    SymmetricLeaf (expand f a) := by
  induction a with
  | nil => exact hf
  | cons u a ih =>
    intro k b c h
    rw [expand,expand,ih _ h,ih _ (h.cons u.drop)]

lemma perm_expand {f : Leaf n} (hf : SymmetricLeaf f)
    {a b : Factors (n+1)} (h : a.Perm b) (j : ℕ) (c : Factors n) :
    expand f a j c = expand f b j c := by
  induction h generalizing j c with
  | nil => rfl
  | cons u h ih =>
    rw [expand,expand,ih (j+1) c,ih j (u.drop :: c)]
  | swap x y l =>
    simp only [expand]
    rw [symmetric_expand hf l j (List.Perm.swap y.drop x.drop c)]
    ring
  | trans _ _ h1 h2 => exact (h1 j c).trans (h2 j c)

lemma compute_perm (p : RegionData n) {a b : Factors n} (h : a.Perm b) :
    compute n p a = compute n p b := by
  induction n with
  | zero =>
    rw [compute,compute,(h.map Row.bias).prod_eq]
  | succ n ih =>
    rw [compute,compute]
    refine perm_expand ?_ h _ _
    intro k c d hc
    have H (u : Row n) : atHeight (compute n) p k c u = atHeight (compute n) p k d u :=
      congrArg (· / ((k:ℚ)+1)) (ih _ (hc.append_left _))
    simp only [heights,H]

lemma expand_diff (f g : Leaf n) (a : Factors (n+1)) (j : ℕ) (c : Factors n) :
    expand (fun i l => f i l - g i l) a j c = expand f a j c - expand g a j c := by
  induction a generalizing j c with
  | nil => rfl
  | cons u a ih =>
    simp only [expand,ih]
    ring

lemma expand_sum {α : Type} (s : Finset α) (f : α → Leaf n)
    (a : Factors (n+1)) (j : ℕ) (c : Factors n) :
    expand (fun i l => ∑ x ∈ s, f x i l) a j c = ∑ x ∈ s, expand (f x) a j c := by
  induction a generalizing j c with
  | nil => rfl
  | cons u a ih => simp only [expand,ih,mul_sum,sum_add_distrib]

end
end BasisSampling.Geometry.Exact.Compute

-- FactorChoices
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

abbrev Flags (k : ℕ) := Fin k → Fin 2
abbrev ArrayOf (n k : ℕ) := Fin k → Row n

def selected (t : Flags k) : ℕ := ∑ i, if t i = 0 then 1 else 0
def leading (a : ArrayOf (n+1) k) (t : Flags k) :=
  ∏ i, if t i = 0 then (a i).coef 0 else 1
def remaining (a : ArrayOf (n+1) k) (t : Flags k) (h : Row n) : ArrayOf n k :=
  fun i => if t i = 0 then h else (a i).drop
def nextFactors (a : ArrayOf (n+1) k) (t : Flags k) (h : Row n) : ArrayOf n (k+1) :=
  Fin.cons h (remaining a t h)

def contribution (p : RegionData (n+1)) (h : Row n) (a : ArrayOf (n+1) k) (t : Flags k)
    (j : ℕ) (b : Factors n) :=
  leading a t * (compute n (face p h)
    (List.replicate (j+1) h ++ (List.ofFn (remaining a t h) ++ b)) /
    (((j + selected t : ℕ) : ℚ)+1))

lemma contribution_head (p : RegionData (n+1)) (h : Row n) (a : ArrayOf (n+1) (k+1))
    (t : Flags k) (d : Fin 2) (j : ℕ) (b : Factors n) :
    contribution p h a (Fin.cons d t) j b =
      if d = 0 then (a 0).coef 0 * contribution p h (fun i => a i.succ) t (j+1) b
      else contribution p h (fun i => a i.succ) t j ((a 0).drop :: b) := by
  let c := List.ofFn (remaining (fun i : Fin k => a i.succ) t h)
  have he : List.ofFn (remaining a (Fin.cons d t) h) =
      (if d = 0 then h else (a 0).drop) :: c := by
    rw [List.ofFn_succ]
    simp [remaining,c]
    rfl
  unfold contribution
  rw [he,List.cons_append]
  have hw : leading a (Fin.cons d t) =
      (if d = 0 then (a 0).coef 0 else 1) * leading (fun i => a i.succ) t := by
    unfold leading; rw [Fin.prod_univ_succ]; simp
  have hc : selected (Fin.cons d t) = (if d = 0 then 1 else 0) + selected t := by
    unfold selected; rw [Fin.sum_univ_succ]; simp
  rw [hw,hc]
  by_cases hd : d = 0
  · rw [if_pos hd,if_pos hd,if_pos hd,if_pos hd,← Nat.add_assoc,mul_assoc]
    rw [compute_perm (face p h) (List.perm_middle (a:=h) (l₁:=List.replicate (j+1) h)
      (l₂:=c ++ b)), List.replicate_succ (n:=j+1)]
    rfl
  · rw [if_neg hd,if_neg hd,if_neg hd,if_neg hd,one_mul,zero_add]
    rw [compute_perm (face p h) (List.Perm.append_left (List.replicate (j+1) h)
      (List.perm_middle (a:=(a 0).drop) (l₁:=c) (l₂:=b)).symm)]

lemma all_flags (p : RegionData (n+1)) (h : Row n) (a : ArrayOf (n+1) k)
    (j : ℕ) (b : Factors n) :
    (∑ t, contribution p h a t j b) =
      expand (fun i l => atHeight (compute n) p i l h) (List.ofFn a) j b := by
  induction k generalizing j b with
  | zero =>
    simp [contribution,leading,selected,expand,atHeight]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)),
      Fintype.sum_prod_type,Fin.sum_univ_two,List.ofFn_succ,expand]
    simp only [show ∀ x : Fin 2 × Flags k, (Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)) x =
        Fin.cons x.1 x.2 from fun _ => rfl,contribution_head, if_pos,one_ne_zero,if_false,
      ← mul_sum,ih]

end
end BasisSampling.Geometry.Exact.Compute

-- EndpointList
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def data (p : ArrayOf n m) : RegionData n := univ.image p
def wall (d : Fin 2) : ℚ := if d = 0 then 2 else -2
def crossing (d : Fin 2) (u : Row (n+1)) :=
  if d = 0 then u.coef 0 < 0 else 0 < u.coef 0
def endpoint (p : ArrayOf (n+1) m) (d : Fin 2) : ArrayOf n (m+1) :=
  Fin.cons (Row.scalar (wall d))
    (fun i => if crossing d (p i) then (p i).root else Row.scalar (wall d))

lemma data_iff (p : ArrayOf n m) (h : Row n) :
    h ∈ data p ↔ ∃ i, p i = h := by simp [data]

lemma data_endpoint (p : ArrayOf (n+1) m) (d : Fin 2) :
    data (endpoint p d) =
      insert (Row.scalar (wall d)) (((data p).filter (crossing d)).image Row.root) := by
  ext h
  simp only [data_iff,mem_insert,mem_image,mem_filter]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i =>
      simp only [endpoint,Fin.cons_succ]
      split
      · exact Or.inr ⟨p i,⟨⟨i,rfl⟩,by assumption⟩,rfl⟩
      · exact Or.inl rfl
  · rintro (rfl | ⟨u,⟨⟨i,rfl⟩,hi⟩,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ, by simp only [endpoint,Fin.cons_succ,if_pos hi]⟩

lemma high_set (p : ArrayOf (n+1) m) : data (endpoint p 0) = upper (data p) := by
  rw [data_endpoint]
  ext
  simp [wall,crossing,upper]

lemma low_set (p : ArrayOf (n+1) m) : data (endpoint p 1) = lower (data p) := by
  rw [data_endpoint]
  ext
  simp [wall,crossing,lower]

def earliest (p : ArrayOf n m) (i : Fin m) :=
  ∀ j, j < i → p j ≠ p i

lemma sum_first (p : ArrayOf n m) (f : Row n → ℚ) :
    (∑ i, if earliest p i then f (p i) else 0) = ∑ h ∈ data p, f h := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => p i) (fun i _ => (data_iff _ _).mpr ⟨i,rfl⟩) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((mem_filter.mp hj).2 i hij he)
    · exact hij
    · exact False.elim ((mem_filter.mp hi).2 j hij he.symm)
  · intro h hh
    let s := univ.filter (fun i => p i = h)
    have hs : s.Nonempty := by
      obtain ⟨j,rfl⟩ := (data_iff _ _).mp hh
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have e := (mem_filter.mp (s.min'_mem hs)).2
    refine ⟨s.min' hs,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
    intro j hj hq
    exact (not_le_of_gt hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _,hq.trans e⟩))

def substitute (p : ArrayOf (n+1) m) (h : Row n) : ArrayOf n m :=
  fun i => Row.restrictTo h (p i)

lemma data_substitute (p : ArrayOf (n+1) m) (h : Row n) :
    data (substitute p h) = face (data p) h := by
  rw [face,data,data,image_image]; rfl

end
end BasisSampling.Geometry.Exact.Compute

-- IntegralStep
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def integralValue (p : ArrayOf n m) (a : ArrayOf n k) :=
  compute n (data p) (List.ofFn a)

def factorRate (a : ArrayOf (n+1) k) (t : Flags k) := leading a t / ((selected t:ℚ) + 1)
def leafValue (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (h : Row n) :=
  ∑ t : Flags k, factorRate a t * integralValue (substitute p h) (nextFactors a t h)

lemma leaf_value (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (h : Row n) :
    leafValue p a h =
      expand (fun i l => atHeight (compute n) (data p) i l h) (List.ofFn a) 0 [] := by
  rw [← all_flags]
  refine sum_congr rfl ?_
  intro t _
  simp [factorRate,integralValue,nextFactors,data_substitute,contribution]
  ring

def multiplier (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (d : Fin 2)
    (i : Fin (m+1)) (t : Flags k) :=
  if earliest (endpoint p d) i then (if d = 0 then factorRate a t else -factorRate a t) else 0

def nextValue (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (d : Fin 2)
    (i : Fin (m+1)) (t : Flags k) :=
  integralValue (substitute p (endpoint p d i)) (nextFactors a t (endpoint p d i))

lemma one_side (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (d : Fin 2) :
    (∑ i, ∑ t, multiplier p a d i t * nextValue p a d i t) =
       if d = 0 then ∑ h ∈ data (endpoint p d), leafValue p a h
       else -(∑ h ∈ data (endpoint p d), leafValue p a h) := by
  rw [← sum_first]
  by_cases hd : d = 0
  · rw [if_pos hd]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : earliest (endpoint p d) i <;>
      simp only [multiplier,if_pos hd,h,if_false,if_true,zero_mul,sum_const_zero,nextValue,leafValue]
  · rw [if_neg hd,←sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : earliest (endpoint p d) i <;>
      simp only [multiplier,if_neg hd,h,if_false,if_true,zero_mul,sum_const_zero,neg_zero,neg_mul,
        sum_neg_distrib,nextValue,leafValue]

theorem integral_step (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) :
    integralValue p a = ∑ d, ∑ i, ∑ t, multiplier p a d i t * nextValue p a d i t := by
  rw [Fin.sum_univ_two,one_side,one_side,if_pos rfl,if_neg one_ne_zero,high_set,low_set,
    ← sub_eq_add_neg,integralValue,compute]
  unfold heights
  rw [expand_diff]
  rw [expand_sum _ (fun h k b => atHeight (compute n) (data p) k b h),
    expand_sum _ (fun h k b => atHeight (compute n) (data p) k b h)]
  simp only [leaf_value]

end
end BasisSampling.Geometry.Exact.Compute

-- IntegralIndex
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def radix (m k : ℕ) := 2*((m+1)*2^k)
lemma radix_pos (m k : ℕ) : 0 < radix m k := by unfold radix; positivity

def paths (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, k => paths m n (k+1) * radix m k

def block (m k z : ℕ) : Fin (radix m k) :=
  ⟨z % radix m k, Nat.mod_lt _ (radix_pos _ _)⟩

def orient (m k z : ℕ) : Fin 2 := (block m k z).divNat
def address (m k z : ℕ) : Fin (m+1) := (block m k z).modNat.divNat
def flags (m k z : ℕ) : Flags k := finFunctionFinEquiv.symm (block m k z).modNat.modNat

lemma sum_split {a b : ℕ} (f : Fin a → Fin b → ℚ) :
    (∑ z : Fin (a*b), f z.divNat z.modNat) = ∑ i, ∑ j, f i j := by
  exact (finProdFinEquiv.symm.sum_comp (fun z => f z.1 z.2)).trans (Fintype.sum_prod_type _)

lemma sum_blocks (m k : ℕ) (f : Fin 2 → Fin (m+1) → Flags k → ℚ) :
    (∑ z : Fin (radix m k), f z.divNat z.modNat.divNat
      (finFunctionFinEquiv.symm z.modNat.modNat)) =
      ∑ d, ∑ i, ∑ t, f d i t := by
  refine (sum_split (fun d j => f d j.divNat (finFunctionFinEquiv.symm j.modNat))).trans ?_
  apply sum_congr rfl
  intro d _
  rw [sum_split (fun i j => f d i (finFunctionFinEquiv.symm j))]
  exact sum_congr rfl (fun i _ => finFunctionFinEquiv.symm.sum_comp (f d i))

lemma sum_paths (m n k : ℕ) (f : Fin 2 → Fin (m+1) → Flags k → ℕ → ℚ) :
    (∑ z : Fin (paths m (n+1) k), f (orient m k z) (address m k z) (flags m k z)
      (z.val / radix m k)) =
      ∑ d, ∑ i, ∑ t, ∑ z : Fin (paths m n (k+1)), f d i t z.val := by
  let g (j : Fin (paths m n (k+1))) (u : Fin (radix m k)) :=
    f u.divNat u.modNat.divNat (finFunctionFinEquiv.symm u.modNat.modNat) j.val
  change (∑ z : Fin (paths m n (k+1) * radix m k), g z.divNat z.modNat) = _
  rw [sum_split g,sum_comm]
  exact sum_blocks m k (fun d i t => ∑ z : Fin (paths m n (k+1)), f d i t z.val)

lemma paths_back (m n k : ℕ) :
    paths m (n+1) k = paths m n k * radix m (k+n) := by
  induction n generalizing k with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,ih,paths,show k+1+n = k+(n+1) by omega]
    ac_rfl

lemma paths_bound (m n k : ℕ) : paths m n k ≤ 2^((m+2+k+n)*n) := by
  induction n generalizing k with
  | zero => simp [paths]
  | succ n ih =>
    have H : radix m k ≤ 2^(m+2+k) := by
      have h := Nat.lt_two_pow_self (n:=m+1)
      rw [radix,←mul_assoc,pow_add,pow_succ,mul_comm (2^(m+1))]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h.le)
    rw [paths]
    refine (Nat.mul_le_mul (ih (k+1)) H).trans ?_
    rw [←pow_add,Nat.mul_succ]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (by rw [show m+2+(k+1)+n = m+2+k+(n+1) by omega]) (by omega))

end
end BasisSampling.Geometry.Exact.Compute

-- IntegralPath
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

structure Packet (m : ℕ) where
  dim : ℕ
  degree : ℕ
  p : ArrayOf dim m
  a : ArrayOf dim degree
  scale : ℚ
  code : ℕ

namespace Packet

def move (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (s : ℚ)
    (d : Fin 2) (j : Fin (m+1)) (t : Flags k) (u : ℕ) : Packet m :=
  let h := endpoint p d j
  ⟨n,k+1,substitute p h,nextFactors a t h,s * multiplier p a d j t,u⟩

def step : Packet m → Packet m
  | ⟨0,k,p,a,s,z⟩ => ⟨0,k,p,a,s,z⟩
  | ⟨_n+1,k,p,a,s,z⟩ =>
    move p a s (orient m k z) (address m k z) (flags m k z) (z / (radix m k))

def score (q : Packet m) : ℚ :=
  if ∀ i, 0 ≤ (q.p i).bias then q.scale * ∏ j, (q.a j).bias else 0

def start (p : ArrayOf n m) (z : ℕ) : Packet m :=
  ⟨n,0,p,Fin.elim0,1,z⟩

lemma dim_step (q : Packet m) : q.step.dim = q.dim - 1 := by
  obtain ⟨_|n,k,p,a,s,z⟩ := q <;> rfl

lemma degree_step (q : Packet m) (hq : 0 < q.dim) : q.step.degree = q.degree+1 := by
  obtain ⟨_|n,k,p,a,s,z⟩ := q
  · exact False.elim (Nat.lt_irrefl _ hq)
  · rfl

lemma trace_shape (p : ArrayOf n m) (z j : ℕ) (hj : j ≤ n) :
    (step^[j] (start p z)).dim = n-j ∧ (step^[j] (start p z)).degree = j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨e,h⟩ := ih (by omega)
    rw [Function.iterate_succ_apply',dim_step,e,degree_step _ (by rw [e];omega),h]
    omega

lemma sum_score (p : ArrayOf n m) (a : ArrayOf n k) (s : ℚ) :
    (∑ z : Fin (paths m n k), score (step^[n] (⟨n,k,p,a,s,z⟩ : Packet m))) =
      s * integralValue p a := by
  induction n generalizing k s with
  | zero =>
    have e : (∀ u ∈ data p, 0 ≤ u.bias) ↔ ∀ i, 0 ≤ (p i).bias := by
      simp [data]
    change (∑ z : Fin 1, score (⟨0,k,p,a,s,z⟩ : Packet m)) = _
    rw [Fin.sum_univ_one]
    simp only [score,integralValue,compute,e,
      ← List.ofFn_comp',List.prod_ofFn]
    split <;> simp_all
  | succ n ih =>
    simp only [Function.iterate_succ_apply,step]
    rw [sum_paths m n k (fun d j t u => score (step^[n] (move p a s d j t u))),
      integral_step,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold move
    rw [ih,mul_assoc]
    rfl

theorem volume_paths (p : ArrayOf n m) :
    (∑ z : Fin (paths m n 0), score (step^[n] (start p z))) = volumeOf (data p) := by
  have he := sum_score p (k:=0) Fin.elim0 1
  simpa only [start,one_mul,integralValue,List.ofFn_zero,volumeOf] using he

end Packet
end
end BasisSampling.Geometry.Exact.Compute

-- IntegralSize
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}
variable {b : ℕ}

lemma endpoint_bits {p : ArrayOf (n+1) m} (hp : ∀ i, (p i).Bounded b)
    (d : Fin 2) (j : Fin (m+1)) : (endpoint p d j).Bounded (2*b+1) := by
  have hw : (Row.scalar (n:=n) (wall d)).Bounded (2*b+1) := by
    apply Row.Bounded.scalar
    unfold wall
    split
    · exact Fits.two.mono (by omega)
    · exact Fits.two.neg.mono (by omega)
  cases j using Fin.cases with
  | zero => exact hw
  | succ i =>
    simp only [endpoint,Fin.cons_succ]
    split
    · exact (hp i).root
    · exact hw

lemma next_bits {a : ArrayOf (n+1) k} (ha : ∀ i, (a i).Bounded b)
    {h : Row n} (hh : h.Bounded (2*b+1)) (t : Flags k) (j : Fin (k+1)) :
    (nextFactors a t h j).Bounded (2*b+1) := by
  cases j using Fin.cases with
  | zero => exact hh
  | succ i =>
    simp only [nextFactors,Fin.cons_succ,remaining]
    split
    · exact hh
    · exact (ha i).drop.mono (by omega)

lemma product_bits {ι : Type} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i, Fits b (f i)) :
    Fits (s.card*b) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Fits.one _
  | @insert a s hs ih =>
    rw [prod_insert hs,card_insert_of_notMem hs,add_mul,one_mul,mul_comm (f a)]
    exact ih.mul (hf a)

lemma selected_le (t : Flags k) : selected t ≤ k := by
  have h : selected t ≤ ∑ _ : Fin k, 1 := sum_le_sum (by intro i _; split <;> decide)
  simpa using h

lemma multiplier_bits (p : ArrayOf (n+1) m) {a : ArrayOf (n+1) k}
    (ha : ∀ i, (a i).Bounded b) (d : Fin 2) (j : Fin (m+1)) (t : Flags k) :
    Fits (k*b+(k+1)) (multiplier p a d j t) := by
  have hf : Fits (k*b) (leading a t) := by
    unfold leading
    rw [show k*b = (univ : Finset (Fin k)).card*b by simp]
    apply product_bits
    intro i
    split
    · exact (ha i).2 0
    · exact Fits.one _
  have hn : Fits (k+1) ((selected t:ℚ)+1) := by
    rw [← Nat.cast_succ]
    exact (Fits.nat _).mono (Nat.succ_le_succ (selected_le t))
  have hr : Fits (k*b+(k+1)) (factorRate a t) := hf.div hn
  unfold multiplier
  split
  · split
    · exact hr
    · exact hr.neg
  · exact Fits.zero _

namespace Packet

def Limited (q : Packet m) (b : ℕ) :=
  (∀ i, (q.p i).Bounded b) ∧ (∀ i, (q.a i).Bounded b) ∧ Fits b q.scale

lemma limit_step {q : Packet m} (h : q.Limited b) (hb : 0 < b) (hk : q.degree ≤ n) :
    q.step.Limited (b*(2*n+8)) := by
  have h₀ : 4*b+2 ≤ b*(2*n+8) := by nlinarith
  obtain ⟨_|r,k,p,a,s,z⟩ := q
  · obtain ⟨hp,ha,hs⟩ := h
    exact ⟨fun i => (hp i).mono (by omega),fun i => (ha i).mono (by omega),hs.mono (by omega)⟩
  · change k ≤ n at hk
    have H : b+(k*b+(k+1)) ≤ b*(2*n+8) := by
      nlinarith [Nat.mul_le_mul_right b hk, Nat.mul_le_mul_left k hb]
    change (∀ i, (p i).Bounded b) ∧ (∀ i, (a i).Bounded b) ∧ Fits b s at h
    obtain ⟨hp,ha,hs⟩ := h
    have he := endpoint_bits hp (orient m k z) (address m k z)
    refine ⟨fun i => ((hp i).restrictTo he).mono h₀,
      fun i => (next_bits ha he (flags m k z) i).mono (by omega),?_⟩
    exact (hs.mul (multiplier_bits p ha (orient m k z) (address m k z) (flags m k z))).mono H

lemma limit_trace {p : ArrayOf n m} (hp : ∀ i, (p i).Bounded b) (z j : ℕ) (hj : j ≤ n) :
    (step^[j] (start p z)).Limited ((b+1)*(2*n+8)^j) := by
  induction j with
  | zero =>
    exact ⟨fun i => (hp i).mono (by simp),fun i => Fin.elim0 i,Fits.one _⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact limit_step (ih (by omega)) (by positivity)
      ((trace_shape p z j (by omega)).2.le.trans (by omega))

lemma code_le (q : Packet m) (j : ℕ) : (step^[j] q).code ≤ q.code := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    generalize (step^[j] q) = u
    obtain ⟨_|r,k,p,a,s,z⟩ := u
    · exact le_rfl
    · exact Nat.div_le_self _ _

end Packet
end
end BasisSampling.Geometry.Exact.Compute

-- RationalProduct
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

def ratPartialProduct {n : ℕ} (a : Fin n → ℚ) (j : ℕ) :=
  ∏ t : Fin n, if t.val < j then a t else 1

lemma rat_product_step {n : ℕ} (a : Fin n → ℚ) (j : ℕ) (hj : j < n) :
    ratPartialProduct a (j+1) = ratPartialProduct a j * a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 1) =
      (if t.val < j then a t else 1) * (if t = k then a t else 1) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [ratPartialProduct,he,prod_mul_distrib]
  simp [k]

lemma rat_product_fits {n b : ℕ} (a : Fin n → ℚ) (h : ∀ i, Fits b (a i))
    (j : ℕ) : Fits (n*b) (ratPartialProduct a j) := by
  have H := product_bits univ (fun t : Fin n => if t.val < j then a t else 1)
    (b:=b) (by intro i; split; exact h i; exact Fits.one _)
  simpa only [ratPartialProduct,card_univ,Fintype.card_fin] using H

lemma Table.prodRat {a : ∀ i, Fin (f i) → ℚ}
    (h : Table O L x (fun i j => ratWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Fraction O L x (fun i => ∏ j, a i j) := by
  have hs := hn.short.mul h.size
  have hh : Computes O L x (fun i => ratWord (ratPartialProduct (a i) (f i))) := by
    apply hn.forNat hx (fun i j => ratWord (ratPartialProduct (a i) j))
    · apply (Computes.constant O hx (ratWord 1)).congr
      intro i; simp [ratPartialProduct]
    · intro κ p j hj
      apply rat_short (hs.reindex p)
      intro t
      exact rat_product_fits _ (fun k => (rat_length _).mono (h.entry_length _ k)) _
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).fraction
      apply ((hp.fraction.mul hv hw).word hw).congr
      intro t; rw [rat_product_step _ _ (hj t)]
  exact hh.fraction.congr (fun i => by simp [ratPartialProduct])

lemma Fraction.prod (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i) → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction O L x (fun i => ∏ j, a i j) := by
  apply Table.prodRat _ hx hn
  apply Table.make hx hn
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw
end
end BasisSampling.Program.Tape

-- RowStore
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

def formWord {n : ℕ} (u : Row n) :=
  frame (ratWord u.bias) (tab (fun j => ratWord (u.coef j)))

def deckWord {n k : ℕ} (p : ArrayOf n k) :=
  tab (fun j => formWord (p j))

def Deck (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {n k : ι → ℕ}
    (p : ∀ i, ArrayOf (n i) (k i)) :=
  Table O L x (fun i j => formWord (p i j))

lemma Form.word {u : ∀ i, Row (n i)} (h : Form O L x u) (hx : Sized L x) (hn : Unary O L x n) :
    Computes O L x (fun i => formWord (u i)) := by
  refine Computes.pair (h.1.word hx) (Table.make hx hn ?_) hx
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).word hw

lemma Computes.form {u : ∀ i, Row (n i)} (h : Computes O L x (fun i => formWord (u i))) :
    Form O L x u := by
  refine ⟨h.left.fraction,?_⟩
  have t : Table O L x (fun i j => ratWord ((u i).coef j)) := h.right
  intro κ p j w hw hi hc
  exact ((t.pull p hi).read hw j hc).fraction

namespace Deck
variable {a : ∀ i, ArrayOf (n i) (k i)}

lemma size (h : Deck O L x a) : Sized L (fun i => deckWord (a i)) :=
  Computes.size h

lemma bounded (hn : Short L n) (hk : Short L k) (hb : Short L b)
    (h : ∀ i j, (a i j).Bounded (b i)) : Sized L (fun i => deckWord (a i)) := by
  apply tab_size hk
  intro κ p j
  apply sized_frame
  · exact rat_short (hb.reindex p) (fun i => (h _ _).1)
  · apply tab_size (hn.reindex p)
    intro μ q l
    exact rat_short ((hb.reindex p).reindex q) (fun i => (h _ _).2 _)

lemma make (hx : Sized L x) (hn : Unary O L x n) (hk : Unary O L x k)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (k (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Deck O L x a := by
  apply Table.make hx hk
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw (hi.seq (hn.reindex p))

lemma pull (h : Deck O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Deck (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  Table.pull h p hi

lemma get (h : Deck O L x a) (hx : Sized L x)
    (j : ∀ i, Fin (k i)) (hj : Unary O L x (fun i => (j i).val)) :
    Form O L x (fun i => a i (j i)) :=
  (Table.read h hx j hj).form

end Deck
end
end BasisSampling.Program.Tape

-- CompareHeights
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma same_decision {P Q : Prop} {d : Decidable P} {e : Decidable Q} (h : P ↔ Q) :
    @decide P d = @decide Q e :=
  Bool.eq_iff_iff.mpr ((@decide_eq_true_eq P d).to_iff.trans
    (h.trans (@decide_eq_true_eq Q e).to_iff.symm))

lemma Fraction.same {a b : ι → ℚ} (u : Fraction O L x a) (v : Fraction O L x b) (hx : Sized L x) :
    Gate O L x (fun i => decide (a i = b i)) := by
  apply ((u.less v hx).two (v.less u hx) hx (fun a b => !a && !b)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

namespace Form
lemma congr {u v : ∀ i, Row (n i)} (h : Form O L x u) (e : ∀ i, u i = v i) :
    Form O L x v := (funext e : u = v) ▸ h

lemma same {a b : ∀ i, Row (n i)} (h : Form O L x a) (v : Form O L x b)
    (hx : Sized L x) (hn : Unary O L x n) :
    Gate O L x (fun i => decide (a i = b i)) := by
  have E := h.1.same v.1 hx
  refine Gate.cong (E.two (Gate.allFin hx hn
    (fun i j => (a i).coef j = (b i).coef j) ?_) hx (· && ·)) ?_
  · intro κ p j w hw hi hc
    apply ((h.2 p j hw hi hc).same (v.2 p j hw hi hc) hw).cong
    intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hb,hc⟩
      exact (Row.mk.injEq _ _ _ _).mpr ⟨hb,funext hc⟩
    · intro he; simp [he]

variable {u : ∀ i, Row (n i + 1)}
lemma top (h : Form O L x u) (hx : Sized L x) :
    Fraction O L x (fun i => (u i).coef 0) :=
  h.2 id (fun _ => 0) hx (Computes.refl O hx) (Unary.constant O hx 0)

lemma drop (h : Form O L x u) : Form O L x (fun i => (u i).drop) := by
  refine ⟨h.1,?_⟩
  intro κ p j w hw hi hc
  exact h.2 p (fun i => (j i).succ) hw hi hc.succ

lemma root (h : Form O L x u) (hx : Sized L x) : Form O L x (fun i => (u i).root) :=
  h.drop.times (((h.top hx).inv hx).neg hx) hx
end Form

namespace Deck
variable {a : ∀ i, ArrayOf (n i) (k i)}

lemma cons (h : Deck O L x a) {u : ∀ i, Row (n i)} (v : Form O L x u)
    (hx : Sized L x) (hn : Unary O L x n) :
    Deck O L x (fun i => Fin.cons (u i) (a i)) := by
  apply (Computes.pair (v.word hx hn) (show Computes O L x (fun i => deckWord (a i)) from h) hx).congr
  intro i
  simp only [deckWord,tab,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,rows_cons]

lemma first (h : Deck O L x a) (hx : Sized L x) (hn : Unary O L x n) (hk : Unary O L x k)
    (j : ∀ i, Fin (k i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (earliest (a i) (j i))) := by
  have v := h.get hx j hj
  refine Gate.cong (Gate.allFin hx hk
    (fun i l => l < j i → a i l ≠ a i (j i)) ?_) ?_
  · intro κ p l w hw hi hc
    have H := (h.pull p hi).get hw l hc
    have t := H.same (v.pull p hi) hw (hi.seq (hn.reindex p))
    have u := hc.lt (hi.seq (hj.reindex p)) hw
    apply (Gate.implies u (t.map (!·)) hw).cong
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Fin.lt_def]
    simp [imp_iff_not_or]
  · intro i
    exact same_decision Iff.rfl

end Deck
end
end BasisSampling.Program.Tape

-- IntegralDigits
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma Natural.radixSize (hm : Unary O L x m) (hk : Unary O L x k) (hx : Sized L x) :
    Natural O L x (fun i => radix (m i) (k i)) :=
  (Natural.const O hx 2).times ((hm.succ.binary hx).times (hk.exponential hx) hx) hx

lemma digit_zero (a : Fin 2) : decide (a.val = 0) = decide (a = 0) := by
  fin_cases a <;> rfl

namespace Natural
variable (hz : Natural O L x f) (hm : Unary O L x m) (hk : Unary O L x k) (hx : Sized L x)
include hz hm hk hx

lemma blockId : Natural O L x (fun i => (block (m i) (k i) (f i)).val) :=
  hz.mod (radixSize hm hk hx) hx

lemma side : Gate O L x (fun i => decide (orient (m i) (k i) (f i) = 0)) := by
  have H := (hm.succ.binary hx).times (hk.exponential hx) hx
  have t : Natural O L x (fun i => (orient (m i) (k i) (f i)).val) :=
    (hz.blockId hm hk hx).div H hx
  apply (t.equal (Natural.const O hx 0) hx).cong
  intro i
  exact digit_zero (orient (m i) (k i) (f i))

lemma lowPart : Natural O L x (fun i => ((block (m i) (k i) (f i)).modNat).val) :=
  (hz.blockId hm hk hx).mod ((hm.succ.binary hx).times (hk.exponential hx) hx) hx

lemma rowId : Unary O L x (fun i => (Compute.address (m i) (k i) (f i)).val) := by
  have t : Natural O L x (fun i => (Compute.address (m i) (k i) (f i)).val) :=
    (hz.lowPart hm hk hx).div (hk.exponential hx) hx
  exact t.smallNat hx (hm.succ.short.below (fun i => (Compute.address _ _ _).isLt.le))

lemma useFlag (j : ∀ i, Fin (k i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (flags (m i) (k i) (f i) (j i) = 0)) := by
  let c := fun i => (block (m i) (k i) (f i)).modNat.modNat
  have u : Natural O L x (fun i => (c i).val) := (hz.lowPart hm hk hx).mod (hk.exponential hx) hx
  have t := (Unary.constant O hx 2).unpackDigit (k:=c) (j:=j) hx hj u
  apply (t.equal (Unary.constant O hx 0) hx).cong
  intro i
  exact digit_zero (flags (m i) (k i) (f i) (j i))

end Natural
end
end BasisSampling.Program.Tape

-- EndpointProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma Form.wallValue {d : ι → Fin 2} (hx : Sized L x)
    (hd : Gate O L x (fun i => decide (d i = 0))) :
    Form O L x (fun i => Row.scalar (n:=n i) (wall (d i))) := by
  apply Form.scalar
  apply (hd.pickRat hx (.constant _ hx 2) (.constant _ hx (-2))).congr
  intro i; simp [wall]

lemma Form.candidate {u : ∀ i, Row (n i+1)} (a : Form O L x u) (hx : Sized L x)
    {d : ι → Fin 2} (hd : Gate O L x (fun i => decide (d i = 0))) :
    Form O L x (fun i => if Compute.crossing (d i) (u i) then (u i).root else Row.scalar (wall (d i))) := by
  have v := a.top hx
  have z := Fraction.constant O hx 0
  have w := hd.choose hx (v.less z hx) (z.less v hx)
  apply (Form.choose w hx (a.root hx) (Form.wallValue hx hd)).congr
  intro i
  by_cases e : d i = 0 <;> simp [Compute.crossing,e]

namespace Deck
variable {p : ∀ i, ArrayOf (n i+1) (m i)}
lemma ends (r : Deck O L x p) (hx : Sized L x) (hn : Unary O L x n) (hm : Unary O L x m)
    {d : ι → Fin 2} (hd : Gate O L x (fun i => decide (d i = 0))) :
    Deck O L x (fun i => endpoint (p i) (d i)) := by
  unfold endpoint
  refine Deck.cons ?_ (Form.wallValue hx hd) hx hn
  apply Deck.make hx hn hm
  intro κ q j w hw hi hc
  exact ((r.pull q hi).get hw j hc).candidate hw (hi.seq (hd.reindex q))

lemma faceTable (r : Deck O L x p) (hx : Sized L x) (hn : Unary O L x n) (hm : Unary O L x m)
    {u : ∀ i, Row (n i)} (h : Form O L x u) :
    Deck O L x (fun i => substitute (p i) (u i)) := by
  apply Deck.make hx hn hm
  intro κ q j w hw hi hc
  have a := (r.pull q hi).get hw j hc
  exact a.drop.plus ((h.pull q hi).times (a.top hw) hw) hw

end Deck
end
end BasisSampling.Program.Tape

-- FactorProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

namespace Natural
variable (hz : Natural O L x f) (hm : Unary O L x m) (hk : Unary O L x k) (hx : Sized L x)
include hz hm hk hx

lemma nSelected :
    Fraction O L x (fun i => (selected (flags (m i) (k i) (f i)) : ℚ)) := by
  let t := fun i => flags (m i) (k i) (f i)
  refine Fraction.congr (Fraction.sum hx hk
    (fun i j => if t i j = 0 then (1:ℚ) else 0) ?_) ?_
  · intro κ p j w hw hi hc
    have u := ((hz.reindex p).after hi).useFlag (hi.seq (hm.reindex p))
      (hi.seq (hk.reindex p)) hw j hc
    apply (u.pickRat hw (.constant _ hw 1) (.constant _ hw 0)).congr
    intro i; simp [t]
  · intro i
    simp [selected,t]

variable {a : ∀ i, ArrayOf (n i+1) (k i)} (h : Deck O L x a)
include h

lemma leadingCoeff :
    Fraction O L x (fun i => leading (a i) (flags (m i) (k i) (f i))) := by
  unfold leading
  apply Fraction.prod hx hk
  intro κ p j w hw hi hc
  have v := ((h.pull p hi).get hw j hc).top hw
  have u := ((hz.reindex p).after hi).useFlag (hi.seq (hm.reindex p))
    (hi.seq (hk.reindex p)) hw j hc
  apply (u.pickRat hw v (.constant _ hw 1)).congr
  intro i; simp

lemma ratio :
    Fraction O L x (fun i => factorRate (a i) (flags (m i) (k i) (f i))) :=
  (hz.leadingCoeff hm hk hx h).div ((hz.nSelected hm hk hx).add (.constant _ hx 1) hx) hx

lemma newFactors (hn : Unary O L x n) {u : ∀ i, Row (n i)} (v : Form O L x u) :
    Deck O L x (fun i => nextFactors (a i) (flags (m i) (k i) (f i)) (u i)) := by
  unfold nextFactors
  refine Deck.cons ?_ v hx hn
  apply Deck.make hx hn hk
  intro κ p j w hw hi hc
  have g := ((hz.reindex p).after hi).useFlag (hi.seq (hm.reindex p))
    (hi.seq (hk.reindex p)) hw j hc
  have r := (h.pull p hi).get hw j hc
  apply (Form.choose g hw (v.pull p hi) r.drop).congr
  intro i; simp [Compute.remaining]

end Natural
end
end BasisSampling.Program.Tape

-- PathController
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

def packetWord {m : ℕ} (q : Packet m) :=
  frame (deckWord q.p) (frame (deckWord q.a) (frame (ratWord q.scale) (bin q.code)))

lemma packet_build {q : ∀ i, Packet (m i)} (hx : Sized L x)
    (p : Deck O L x (fun i => (q i).p)) (a : Deck O L x (fun i => (q i).a))
    (u : Fraction O L x (fun i => (q i).scale)) (z : Natural O L x (fun i => (q i).code)) :
    Computes O L x (fun i => packetWord (q i)) :=
  Computes.pair p (Computes.pair a (Computes.pair (u.word hx) z hx) hx) hx

lemma Computes.movePacket (hx : Sized L x) (hm : Unary O L x m)
    (hn : Unary O L x n) (hk : Unary O L x k)
    (p : ∀ i, ArrayOf (n i+1) (m i)) (a : ∀ i, ArrayOf (n i+1) (k i))
    (u : ι → ℚ) (z : ι → ℕ)
    (h : Computes O L x (fun i => packetWord (⟨n i+1,k i,p i,a i,u i,z i⟩ : Packet (m i)))) :
    Computes O L x (fun i => packetWord
      (Packet.step (⟨n i+1,k i,p i,a i,u i,z i⟩ : Packet (m i)))) := by
  have P : Deck O L x p := h.left
  have A : Deck O L x a := h.right.left
  have Y : Fraction O L x u := h.right.right.left.fraction
  have Z : Natural O L x z := h.right.right.right
  let j := fun i => Compute.address (m i) (k i) (z i)
  let d := fun i => orient (m i) (k i) (z i)
  let t := fun i => flags (m i) (k i) (z i)
  have D := Z.side hm hk hx
  have J := Z.rowId hm hk hx
  have E := P.ends hx hn hm D
  have C := E.get hx j J
  have G := E.first hx hn hm.succ j J
  have R := Z.ratio hm hk hx A
  have S := D.pickRat hx R (R.neg hx)
  have U : Fraction O L x (fun i => multiplier (p i) (a i) (d i) (j i) (t i)) := by
    apply (G.pickRat hx S (.constant _ hx 0)).congr
    intro i
    simp [multiplier,d,t]
  refine packet_build hx ?_ ?_ ?_ ?_
  · exact P.faceTable hx hn hm C
  · exact Z.newFactors hm hk hx A hn C
  · exact Y.mul U hx
  · exact Z.div (Natural.radixSize hm hk hx) hx

lemma decomposition_packet (q : ∀ i, Packet (m i)) (h : ∀ i, 0 < (q i).dim) :
    ∃ (d : ι → ℕ) (p : ∀ i, ArrayOf (d i+1) (m i))
      (a : ∀ i, ArrayOf (d i+1) (q i).degree),
    ∀ i, q i = ⟨d i+1,(q i).degree,p i,a i,(q i).scale,(q i).code⟩ := by
  have H (i : ι) : ∃ (d : ℕ) (p : ArrayOf (d+1) (m i)) (a : ArrayOf (d+1) (q i).degree),
      q i = ⟨d+1,(q i).degree,p,a,(q i).scale,(q i).code⟩ := by
    have e := h i
    generalize q i = r at *
    obtain ⟨_|r,k,p,a,s,z⟩ := r
    · exact False.elim (Nat.lt_irrefl _ e)
    · exact ⟨r,p,a,rfl⟩
  choose d p a he using H
  exact ⟨d,p,a,he⟩

lemma Computes.packetStep {q : ∀ i, Packet (m i)} (h : Computes O L x (fun i => packetWord (q i)))
    (hx : Sized L x) (hm : Unary O L x m) (hn : Unary O L x (fun i => (q i).dim))
    (hk : Unary O L x (fun i => (q i).degree)) (hq : ∀ i, 0 < (q i).dim) :
    Computes O L x (fun i => packetWord (q i).step) := by
  obtain ⟨d,p,a,e⟩ := decomposition_packet q hq
  have hd : Unary O L x d := by
    apply (hn.sub (Unary.constant O hx 1) hx).congr
    intro i; rw [e]; simp
  refine (Computes.movePacket hx hm hd hk p a (fun i => (q i).scale) (fun i => (q i).code)
    (h.congr (fun i => congrArg packetWord (e i)))).congr ?_
  intro i
  exact congrArg (fun r : Packet (m i) => packetWord r.step) (e i).symm

end
end BasisSampling.Program.Tape

-- PathBudget
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

def capacity (m n : ℕ) := 2^((m+2*n+8)^2)

lemma path_capacity {m n j : ℕ} (hj : j ≤ n) : paths m j 0 ≤ capacity m n := by
  refine (paths_bound _ _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma growth_capacity {m n j : ℕ} (hj : j ≤ n) : (2*n+8)^j ≤ capacity m n := by
  have H := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=2*n+8)).le j
  rw [←pow_mul] at H
  refine H.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

lemma form_budget {n : ℕ} (u : Row n) : u.Bounded (formWord u).length := by
  rw [formWord,frame_length]
  refine ⟨(rat_length _).mono (by omega),?_⟩
  intro i
  have h : (ratWord (u.coef i)).length ≤ (tab (fun j => ratWord (u.coef j))).length :=
    length_in_rows _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact (rat_length _).mono (by omega)

lemma deck_budget {m n : ℕ} (p : ArrayOf n m) (i : Fin m) :
    (p i).Bounded (deckWord p).length :=
  (form_budget _).mono (length_in_rows _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

lemma packet_length {q : ∀ i, Packet (m i)}
    (hm : Short L m) (hn : Short L (fun i => (q i).dim)) (hk : Short L (fun i => (q i).degree))
    (hb : Short L b) (h : ∀ i, (q i).Limited (b i)) (hz : Small L (fun i => (q i).code)) :
    Sized L (fun i => packetWord (q i)) := by
  apply sized_frame
  · exact Deck.bounded hn hm hb (fun i => (h i).1)
  apply sized_frame
  · exact Deck.bounded hn hk hb (fun i => (h i).2.1)
  exact sized_frame (rat_short hb (fun i => (h i).2.2)) hz.sized

lemma trace_length {p : ∀ i, ArrayOf (n i) (m i)}
    (hm : Short L m) (hn : Short L n) (hp : Sized L (fun i => deckWord (p i)))
    (hs : Short L (fun i => capacity (m i) (n i))) (hz : Small L f) (hj : ∀ i, g i ≤ n i) :
    Sized L (fun i => packetWord (Packet.step^[g i] (Packet.start (p i) (f i)))) := by
  have H := fun i => Packet.trace_shape (p i) (f i) (g i) (hj i)
  apply packet_length hm
    (hn.below (fun i => (H i).1.le.trans (Nat.sub_le _ _)))
    (hn.below (fun i => (H i).2.le.trans (hj i)))
    ((hp.add (.const L 1)).mul (hs.below (fun i => growth_capacity (m:=m i) (hj i))))
  · intro i
    exact Packet.limit_trace (deck_budget (p i)) (f i) (g i) (hj i)
  · exact hz.below (fun i => Packet.code_le (Packet.start (p i) (f i)) (g i))

lemma Unary.pathCount (h : Unary O L x n) (hx : Sized L x) (hm : Unary O L x m)
    (hs : Short L (fun i => capacity (m i) (n i))) :
    Unary O L x (fun i => paths (m i) (n i) 0) := by
  apply Computes.smallNat _ hx (hs.below (fun i => path_capacity (le_refl _)))
  apply h.forValue hx (fun i j => paths (m i) j 0) _ (Small.ofShort hs)
  · exact fun _ _ hj => path_capacity hj
  · intro κ p j hj w hw hi hc hv
    have r := Natural.radixSize (hi.seq (hm.reindex p)) hc hw
    apply (hv.times r hw).congr
    intro i; rw [paths_back,Nat.zero_add]
  · exact Natural.const O hx 1

end
end BasisSampling.Program.Tape

-- VolumeProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma Computes.score {q : ∀ i, Packet (m i)} (h : Computes O L x (fun i => packetWord (q i)))
    (hx : Sized L x) (hm : Unary O L x m) (hk : Unary O L x (fun i => (q i).degree)) :
    Fraction O L x (fun i => (q i).score) := by
  have P : Deck O L x (fun i => (q i).p) := h.left
  have A : Deck O L x (fun i => (q i).a) := h.right.left
  have S : Fraction O L x (fun i => (q i).scale) := h.right.right.left.fraction
  have E : Gate O L x (fun i => decide (∀ j, 0 ≤ ((q i).p j).bias)) := by
    refine Gate.cong (Gate.allFin hx hm (fun i j => 0 ≤ ((q i).p j).bias) ?_) ?_
    · intro κ p j w hw hi hc
      have u := ((P.pull p hi).get hw j hc).1
      apply ((u.less (.constant _ hw 0) hw).map (!·)).cong
      intro i
      apply Bool.eq_iff_iff.mpr
      simp
    · exact fun _ => same_decision Iff.rfl
  have F : Fraction O L x (fun i => ∏ j, ((q i).a j).bias) := by
    apply Fraction.prod hx hk
    intro κ p j w hw hi hc
    exact ((A.pull p hi).get hw j hc).1
  apply (E.pickRat hx (S.mul F hx) (.constant _ hx 0)).congr
  intro i
  simp [Packet.score]

namespace Deck
variable {p : ∀ i, ArrayOf (n i) (m i)}
    (h : Deck O L x p) (hx : Sized L x) (hm : Unary O L x m) (hn : Unary O L x n)
    (hs : Short L (fun i => capacity (m i) (n i)))
include h hx hm hn hs

lemma path (z : Natural O L x f) :
    Fraction O L x (fun i => Packet.score (Packet.step^[n i] (Packet.start (p i) (f i)))) := by
  let a := fun i j => Packet.step^[j] (Packet.start (p i) (f i))
  have C : Computes O L x (fun i => packetWord (a i (n i))) := by
    apply hn.forNat hx (fun i j => packetWord (a i j))
    · apply packet_build hx
      · exact h
      · apply (Computes.constant O hx []).congr
        intro i; simp [a,Packet.start,tab,rows]
      · exact Fraction.constant O hx 1
      · exact z
    · intro κ q j hj
      exact trace_length (p:=fun i => p (q i)) (hm.short.reindex q) (hn.short.reindex q)
        (h.size.reindex q) (hs.reindex q) (z.small.reindex q) hj
    · intro κ q j hj w hw hi hc hu
      let S := fun i => a (q i) (j i)
      have H := fun i => Packet.trace_shape (p (q i)) (f (q i)) (j i) (hj i).le
      have e : Unary (fun i => O (q i)) (fun i => L (q i)) w (fun i => (S i).dim) :=
        ((show Unary _ _ _ _ from hi.seq (hn.reindex q)).sub hc hw).congr
          (fun i => (H i).1.symm)
      have t := Computes.packetStep (q:=S) hu hw (hi.seq (hm.reindex q)) e
        (hc.congr (fun i => (H i).2.symm)) (fun i => (Nat.sub_pos_of_lt (hj i)).trans_eq (H i).1.symm)
      apply t.congr
      intro i; simp only [S,a,Function.iterate_succ_apply']
  exact Computes.score (q:=fun i => a i (n i)) C hx hm
    (hn.congr (fun i => (Packet.trace_shape (p i) (f i) (n i) le_rfl).2.symm))

theorem volume :
    Fraction O L x (fun i => volumeOf (data (p i))) := by
  refine Fraction.congr (Fraction.sum hx (hn.pathCount hx hm hs)
    (fun i z => Packet.score (Packet.step^[n i] (Packet.start (p i) z.val))) ?_)
      (fun i => Packet.volume_paths (p i))
  intro κ q j w hw hi hc
  exact (h.pull q hi).path hw (hi.seq (hm.reindex q)) (hi.seq (hn.reindex q))
    (hs.reindex q) (hc.binary hw)

end Deck
end
end BasisSampling.Program.Tape

-- RegionLists
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma deck_rows {m n : ℕ} (a : ArrayOf n m) :
    deckWord a = rows ((List.ofFn a).map formWord) := by
  exact congrArg rows (List.ofFn_comp' a formWord)

lemma data_append {m n k : ℕ} (a : ArrayOf n m) (b : ArrayOf n k) :
    data (Fin.append a b) = data a ∪ data b := by
  ext u
  simp only [data_iff,mem_union,← List.mem_ofFn,List.ofFn_fin_append,List.mem_append]

lemma data_cons {m n : ℕ} (u : Row n) (a : ArrayOf n m) :
    data (Fin.cons u a) = insert u (data a) := by
  ext v
  simp only [data_iff,mem_insert,← List.mem_ofFn,List.ofFn_cons,List.mem_cons]

lemma Deck.append {a : ∀ i, ArrayOf (n i) (m i)} {b : ∀ i, ArrayOf (n i) (k i)}
    (u : Deck O L x a) (v : Deck O L x b) (hx : Sized L x) :
    Deck O L x (fun i => Fin.append (a i) (b i)) := by
  have hw (u v w : Bits) : frame u (v ++ w) = frame u v ++ w := by
    induction u with
    | nil => rfl
    | cons b u ih => simp only [frame,ih,List.cons_append]
  have H (l r : List Bits) : rows (l++r) = rows l ++ rows r := by
    induction l with
    | nil => rfl
    | cons h l ih =>
      rw [List.cons_append,rows_cons,ih,rows_cons]
      exact hw _ _ _
  have hv : Computes O L x (fun i => deckWord (a i) ++ deckWord (b i)) :=
    Computes.append u v hx
  apply hv.congr
  intro i
  change _ = deckWord _
  rw [deck_rows,deck_rows,deck_rows,List.ofFn_fin_append,List.map_append,H]

def axisRows (s : Instance) {d : ℕ} (a : s.AxisIndex → Row d) : ArrayOf d s.dim :=
  fun i => a (s.layout.symm i)

lemma axis_data (s : Instance) {d : ℕ} (a : s.AxisIndex → Row d) :
    data (axisRows s a) = univ.image a := by
  ext u
  rw [data_iff,mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,mem_univ _,rfl⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨s.layout i,by simp [axisRows]⟩

lemma Computes.axisDeck (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hx : Sized L x) (hn : Unary (fun i => (s i).oracle) L x n)
    (a : ∀ i, (s i).AxisIndex → Row (n i))
    (read : AxisForms (s:=s) (fun i => (s i).oracle) L x a) :
    Deck (fun i => (s i).oracle) L x (fun i => axisRows (s i) (a i)) := by
  apply Deck.make hx hn (h.dimensionOf hx)
  intro κ p j w hw hi hc
  exact read p _ hw hi ((hi.seq (h.reindex p)).axisLength hw j hc)

end
end BasisSampling.Program.Tape

-- TileRowsProgram
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

def tileRows (s : Instance) {d : ℕ} (e : s.AxisIndex → Fin d) (a : s.Perm) :
    ArrayOf d (s.dim+1) :=
  Fin.cons (tileCap s.base s.basisFrame e a) (axisRows s (tileGaps s.base s.basisFrame e a))

lemma tile_rows_data (s : Instance) {d : ℕ} (e : s.AxisIndex → Fin d) (a : s.Perm) :
    data (tileRows s e a) = tileData s.base s.basisFrame e a := by
  rw [tileRows,data_cons,axis_data,tileData]

lemma Instance.frame_exact (s : Instance) (j k : s.AxisIndex) :
    queryFrame (independence s.I) s.base s.basisFrame j k =
    frameQ s.base s.basisFrame j k := by
  have H := (queryFrame_eq s.hm (independence_ok s.I) s.base s.basisFrame j k).trans
    (frameQ_eq s.base s.basisFrame j k).symm
  exact_mod_cast H

lemma Instance.slack_exact (s : Instance) (S : Subsets s.n) :
    querySlack (observed s.oracle) s.p S = slackQ s.I s.p S := by
  change querySlack (independence s.I) s.p S = _
  have H := (querySlack_eq s.hm (independence_ok s.I) s.p S).trans (slackQ_eq _ _ _).symm
  exact_mod_cast H

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    {e : ∀ i, (s i).AxisIndex → Fin (n i)}
    (he : AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i j => Row.project (e i j)))
include h he

lemma coordinateRows :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i => firstRows (s i).base (s i).basisFrame (e i)) := by
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  unfold firstRows
  apply H.linear hw
  intro μ q k z hz hu hk
  have U := hu.seq (H.reindex q)
  have f := (U.conditioning hz).frameValue U hz (fun i => j (q i)) k
    (hu.seq (hc.reindex q)) hk
  exact ⟨f.congr (fun i => (s (p (q i))).frame_exact _ _),
    he (p ∘ q) k hz (hu.seq (hi.reindex q)) hk⟩

variable (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val))
include ha

lemma gapRows :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i => tileGaps (s i).base (s i).basisFrame (e i) (a i)) := by
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  unfold tileGaps
  apply H.linear hw
  intro μ q k z hz hu hk
  have U := hu.seq (H.reindex q)
  have Z := hu.seq (hi.reindex q)
  have f := Positions.change (τ:=fun i => a (p (q i)))
    (σ:=fun i => (s (p (q i))).base) (ha.pull (p ∘ q) Z) (U.orderPositions hz)
    hz (U.dim hz) (fun i => j (q i)) k (hu.seq (hc.reindex q)) hk
  exact ⟨f.rat hz,h.coordinateRows he (p ∘ q) k hz Z hk⟩

include hx
lemma capRow : Form (fun i => (s i).oracle) L x
    (fun i => tileCap (s i).base (s i).basisFrame (e i) (a i)) := by
  unfold tileCap
  refine Form.minus (Form.scalar (Fraction.constant _ hx 1)) ?_ hx
  apply h.linear hx
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  have u := H.slackFraction hw (Positions.prefixMask (σ:=fun i => (a (p i)).val) (ha.pull p hi) hw (H.dim hw) hc)
  exact ⟨u.congr (fun i => (s (p i)).slack_exact _),h.gapRows he a ha p j hw hi hc⟩

lemma tileDeck (hn : Unary (fun i => (s i).oracle) L x n) :
    Deck (fun i => (s i).oracle) L x (fun i => tileRows (s i) (e i) (a i)) := by
  unfold tileRows
  refine Deck.cons ?_ (h.capRow hx he a ha) hx hn
  exact h.axisDeck hx hn (fun i => tileGaps (s i).base (s i).basisFrame (e i) (a i))
    (h.gapRows he a ha)
end Computes
end
end BasisSampling.Program.Tape

-- SingleRegion
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma Instance.capacity_le (s : Instance) {m n : ℕ} (hm : m ≤ 4*s.dim+2) (hn : n ≤ 2*s.dim) :
    capacity m n ≤ s.allowance^81 := by
  have hd : s.dim ≤ s.n+1 := free_le _ _ _
  have hx : s.n ≤ s.input.length := Rare.dimension_le _
  have he : m+2*n+8 ≤ (s.input.length+2)*9 := by omega
  rw [capacity,Instance.allowance,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [mul_pow,show (9:ℕ)^2 = 81 from rfl] using Nat.pow_le_pow_left he 2

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h

lemma singleCoords :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i j => Row.project ((s i).layout j)) := by
  intro κ p j w hw hi hc
  exact Form.project hw _ ((hi.seq (h.reindex p)).axisRank hw j hc)

lemma leftCoords :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i j => Row.project ((s i).pairLayout (.inl j))) := by
  intro κ p j w hw hi hc
  exact Form.project hw _ ((hi.seq (h.reindex p)).axisRank hw j hc)

lemma rightCoords :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i j => Row.project ((s i).pairLayout (.inr j))) := by
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  exact Form.project hw _ ((H.dimensionOf hw).add (H.axisRank hw j hc) hw)
end Computes

theorem implement_tile : TileAlgorithm := by
  intro ι s L x h hx hs a ha
  have d := h.dimensionOf hx
  have P := h.tileDeck hx (s:=s) (e:=fun i => (s i).layout) (h.singleCoords) a ha d
  have B : Short L (fun i => capacity ((s i).dim+1) (s i).dim) :=
    (hs.pow 81).below (fun i => (s i).capacity_le (by omega) (by omega))
  apply (P.volume hx d.succ d B).congr
  intro i
  rw [tile_rows_data]
  rfl

end
end BasisSampling.Program.Tape

-- JointRegion
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

namespace Instance
variable (s : Instance)
def lowShift (j : s.AxisIndex) :=
  loRow (N s.p) (s.pairLayout (.inl j)) (s.pairLayout (.inr j))
def highShift (j : s.AxisIndex) :=
  hiRow (N s.p) (s.pairLayout (.inl j)) (s.pairLayout (.inr j))

def jointRows (a b : s.Perm) :=
  Fin.append
    (Fin.append (tileRows s (s.pairLayout ∘ Sum.inl) a)
                (tileRows s (s.pairLayout ∘ Sum.inr) b))
    (Fin.append (axisRows s s.lowShift) (axisRows s s.highShift))

lemma joint_data (a b : s.Perm) :
    data (s.jointRows a b) = pairData s.base s.basisFrame s.pairLayout a b := by
  rw [jointRows,data_append,data_append,data_append,tile_rows_data,tile_rows_data,axis_data,axis_data]
  rfl
end Instance

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
include h
lemma displacement :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i j =>
      diffRow ((s i).pairLayout (.inl j)) ((s i).pairLayout (.inr j))) := by
  intro κ p j w hw hi hc
  exact (h.rightCoords p j hw hi hc).minus (h.leftCoords p j hw hi hc) hw

lemma lowerShift :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i => (s i).lowShift) := by
  intro κ p j w hw hi hc
  have r := ((hi.seq (h.reindex p)).budgetN hw).radius hw
  exact (h.displacement p j hw hi hc).minus (Form.scalar r) hw

lemma upperShift :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i => (s i).highShift) := by
  intro κ p j w hw hi hc
  have r := ((hi.seq (h.reindex p)).budgetN hw).radius hw
  exact (Form.scalar ((Fraction.constant _ hw 3).mul r hw)).minus (h.displacement p j hw hi hc) hw

lemma pairDeck (hx : Sized L x) (a b : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hb : Positions (fun i => (s i).oracle) L x (fun i => (b i).val)) :
    Deck (fun i => (s i).oracle) L x (fun i => (s i).jointRows (a i) (b i)) := by
  have d := (Unary.constant _ hx 2).mul (h.dimensionOf hx) hx
  have A := h.tileDeck (e:=fun i => (s i).pairLayout ∘ Sum.inl) hx h.leftCoords a ha d
  have B := h.tileDeck (e:=fun i => (s i).pairLayout ∘ Sum.inr) hx h.rightCoords b hb d
  have C := h.axisDeck hx d (fun i => (s i).lowShift) h.lowerShift
  have D := h.axisDeck hx d (fun i => (s i).highShift) h.upperShift
  exact (A.append B hx).append (C.append D hx) hx
end Computes

theorem implement_joint : JointAlgorithm := by
  intro ι s L x h hx hs a b ha hb
  have d := h.dimensionOf hx
  have n := (Unary.constant _ hx 2).mul d hx
  have m := (d.succ.add d.succ hx).add (d.add d hx) hx
  have B : Short L (fun i => capacity
      ((s i).dim+1+((s i).dim+1)+((s i).dim+(s i).dim)) (2*(s i).dim)) :=
    (hs.pow 81).below (fun i => (s i).capacity_le (by omega) le_rfl)
  apply ((h.pairDeck hx a b ha hb).volume hx m n B).congr
  intro i
  rw [Instance.joint_data]
  rfl

end
end BasisSampling.Program.Tape

-- MatroidSampler
open BasisSampling.Program.Tape

theorem solution : Atlas500.GroupC.TCS2861 :=
  sufficient_volumes implement_tile implement_joint
