import DirectionSize

/-! Quantified contraction and containment with the rounded
direction. A cut loses at least 1/(32 n^5) of the determinant. -/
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
