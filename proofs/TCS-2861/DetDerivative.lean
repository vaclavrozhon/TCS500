import ComputeOrder
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Jacobi's identity over integer polynomials. Differentiating
one column at a time gives the traces used in the determinant
algorithm. No division in a polynomial ring is required. -/
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev PMat (ι : Type) := Matrix ι ι ℤ[X]
abbrev ZMat (ι : Type) := Matrix ι ι ℤ

lemma replace_prod (A : PMat ι) (σ : Equiv.Perm ι) (j : ι) :
    (∏ i, (A.updateCol j (fun k => derivative (A k j))) (σ i) i) =
    (∏ i ∈ univ.erase j, A (σ i) i) * derivative (A (σ j) j) := by
  rw [← prod_erase_mul _ _ (mem_univ j),Matrix.updateCol_apply,if_pos rfl]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_apply,if_neg (mem_erase.mp hi).1]

lemma columns (A : PMat ι) :
    derivative A.det = ∑ j, (A.updateCol j (fun k => derivative (A k j))).det := by
  simp only [Matrix.det_apply,Units.smul_def,map_sum,map_zsmul,derivative_prod_finset,
    Finset.smul_sum,replace_prod]
  rw [sum_comm]

def pencil (M : ZMat ι) : PMat ι := 1 - (X:ℤ[X]) • M.map C

omit [Fintype ι] in
lemma pencil_diff (M : ZMat ι) (j : ι) :
    (fun k => derivative (pencil M k j)) = -(M.map C).col j := by
  funext k
  by_cases hk : k = j <;> simp [pencil,Matrix.col,hk]

lemma jacobi (M : ZMat ι) :
    derivative M.charpolyRev = -((pencil M).adjugate * M.map C).trace := by
  change derivative (pencil M).det = _
  rw [columns,Matrix.trace,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pencil_diff,← Matrix.cramer_apply,map_neg,Pi.neg_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

end
end BasisSampling.Program.Determinant
