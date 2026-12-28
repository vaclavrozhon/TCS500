import DeterministicRoutines
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A rank-one update for an approximate central cut. The
direction v need only have norm at most one. A small additive
error in the separating plane is absorbed by the dilation. -/
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

def ball (n : ℕ) := {z : Fin n → ℝ | z ⬝ᵥ z ≤ 1}
def dilation (t : ℝ) := 1 + 4*t^2
def shrinkMap (t : ℝ) (v : Fin n → ℝ) :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - t • Matrix.vecMulVec v v
def update (t : ℝ) (v : Fin n → ℝ) := dilation t • shrinkMap t v

lemma amount {h q : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) (hq : q ≤ 1)
    (hl : -1 ≤ h) (hh : h ≤ t) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2*t ∧ a - t*(h+a*q) = t := by
  have hp : 0 < 1-t*q := by nlinarith
  refine ⟨t*(1+h)/(1-t*q),div_nonneg (mul_nonneg ht.le (by linarith)) hp.le,?_,?_⟩
  · rw [div_le_iff₀ hp]
    have hu : 1+h ≤ 2*(1-t*q) := by nlinarith
    nlinarith
  · field_simp
    ring

lemma inside {a : ℝ} (ht : 0 < t) (hv : v ∈ ball n) (hz : z ∈ ball n)
    (hh : v ⬝ᵥ z ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 2*t) :
    (z + a • v) ⬝ᵥ (z + a • v) ≤ dilation t ^ 2 := by
  have hq : v ⬝ᵥ v ≤ 1 := hv
  have hs : z ⬝ᵥ z ≤ 1 := hz
  have h1 : a * (v ⬝ᵥ z) ≤ 2*t^2 := by nlinarith
  have h2 : a^2 * (v ⬝ᵥ v) ≤ 4*t^2 := by
    have hu := mul_le_mul_of_nonneg_left hq (sq_nonneg a)
    nlinarith
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm z v,dilation]
  nlinarith only [h1,h2,hs,sq_nonneg (t^2)]

lemma act (v z : Fin n → ℝ) (t : ℝ) :
    (shrinkMap t v).mulVec z = z - (t * (v ⬝ᵥ z)) • v := by
  rw [shrinkMap,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
  ext i
  simp [Matrix.mulVec,Matrix.vecMulVec,dotProduct,Finset.mul_sum,mul_left_comm,mul_comm]

theorem cut (ht : 0 < t) (ht' : t ≤ 1/4) (hv : v ∈ ball n) (hz : z ∈ ball n)
    (hl : -1 ≤ v ⬝ᵥ z) (hh : v ⬝ᵥ z ≤ t) :
    ∃ y ∈ ball n, (update t v).mulVec y = z + t • v := by
  obtain ⟨a,ha,ha',he⟩ := amount ht ht' (show v ⬝ᵥ v ≤ 1 from hv) hl hh
  have hd : 0 < dilation t := by unfold dilation; positivity
  refine ⟨(dilation t)⁻¹ • (z + a • v),?_,?_⟩
  · unfold ball
    simp only [Set.mem_ofPred_eq,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←pow_two,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact inside ht hv hz hh ha ha'
  · rw [update,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_inv_smul₀ hd.ne',act,
      dotProduct_add,dotProduct_smul,smul_eq_mul,add_sub_assoc,←sub_smul,he]

end
end BasisSampling.Geometry.Ellipsoid
