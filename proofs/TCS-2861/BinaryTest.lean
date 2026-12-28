import InputRows

/-! A rational test for the sign of a real affine form, using only
the grid position. The whole box is safe whenever the test answers.
An identically constant form is always settled, even at zero. -/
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
