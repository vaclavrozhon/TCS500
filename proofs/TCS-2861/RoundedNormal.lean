import EllipsoidVolume

/-! Rounding a nonzero integer normal to bounded integer coordinates.
We divide by the largest absolute entry. At least one coordinate
then reaches the bound exactly, including when that entry is negative. -/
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
