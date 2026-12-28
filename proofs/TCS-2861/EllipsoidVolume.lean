import EllipsoidCut

/-! The shrink in the cut direction dominates the dilation in all
directions. The determinant calculation uses a one-column product. -/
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
