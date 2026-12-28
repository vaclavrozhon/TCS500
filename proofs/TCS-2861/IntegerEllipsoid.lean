import DirectionCut

/-! Clearing denominators in one update. The matrix and center
share one integer denominator. Its growth factor depends only on
the dimension, even for arbitrarily large separating normals. -/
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
