import MixProgram

/-! A uniform price for the exact correction. Neither executable code
nor its precision constant needs to know the exponent in the cost
estimate for the rare branch. -/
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
