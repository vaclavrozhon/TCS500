import ComparisonTail

/-! A polynomial per-stage cost gives a polynomial expected cost.
The constant depends only on the exponent of the stage-cost bound.
The proof permits all prefixes to continue up to the threshold. -/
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
