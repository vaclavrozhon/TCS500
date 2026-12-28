import SlackSize
/-! An explicit lower bound on every admissible order, including for
proper tight chains. This uses the entire input length before any split. -/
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
