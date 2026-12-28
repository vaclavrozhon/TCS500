import RoundedNormal

/-! A bounded direction has dot product at most one with each
point of the unit ball. A peak coordinate supplies the matching
lower estimate needed for determinant progress. -/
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
