import SampleOrders
import FiniteWalk

/-! The precision bound from the actual binary input. No oracle for
slack, lower bound on its positive values, or lower bound on the mass
of one order is supplied to the algorithm. -/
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
