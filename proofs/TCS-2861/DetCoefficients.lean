import DetDerivative

/-! The two coefficient identities of the Faddeev–LeVerrier
recurrence. Store the coefficient of the reversed characteristic
polynomial and the corresponding coefficient of the adjugate. -/
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def layer (A : PMat ι) (k : ℕ) : ZMat ι := Matrix.of fun i j => (A i j).coeff k

def recordOf (M : ZMat ι) (k : ℕ) := (M.charpolyRev.coeff k, layer (pencil M).adjugate k)

omit [DecidableEq ι] in
lemma multiply_layer (A : PMat ι) (M : ZMat ι) (k : ℕ) :
    layer (A * M.map C) k = layer A k * M := by
  ext i j
  simp only [layer,Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,
    Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C]

omit [DecidableEq ι] in
lemma trace_layer (A : PMat ι) (k : ℕ) : A.trace.coeff k = (layer A k).trace := by
  simp [Matrix.trace,layer]

lemma trace_step (M : ZMat ι) (k : ℕ) :
    (recordOf M (k+1)).1 * ((k:ℤ)+1) = -((recordOf M k).2 * M).trace := by
  have hh := congrArg (fun p : ℤ[X] => p.coeff k) (jacobi M)
  simp only [Polynomial.coeff_derivative,Polynomial.coeff_neg,trace_layer,multiply_layer] at hh
  exact hh

lemma adj_eq (M : ZMat ι) :
    (pencil M).adjugate = M.charpolyRev • (1 : PMat ι) +
      (X:ℤ[X]) • ((pencil M).adjugate * M.map C) := by
  have hh := Matrix.adjugate_mul (pencil M)
  rw [show (pencil M).adjugate * pencil M =
      (pencil M).adjugate - (X:ℤ[X]) • ((pencil M).adjugate * M.map C) by
        change (pencil M).adjugate * (1 - (X:ℤ[X]) • M.map C) = _
        rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]] at hh
  exact sub_eq_iff_eq_add.mp hh

lemma adj_entry (M : ZMat ι) (i j : ι) (k : ℕ) :
    ((pencil M).adjugate i j).coeff k = M.charpolyRev.coeff k * (1 : ZMat ι) i j +
      (X * ((pencil M).adjugate * M.map C) i j).coeff k := by
  have hh := congrArg (fun A : PMat ι => (A i j).coeff k) (adj_eq M)
  by_cases h : i = j <;> simpa [Matrix.one_apply,h] using hh

lemma record_start (M : ZMat ι) : recordOf M 0 = (1,1) := by
  have he : M.charpolyRev.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev]
  refine Prod.ext he ?_
  ext i j
  change ((pencil M).adjugate i j).coeff 0 = _
  rw [adj_entry,he]
  simp

lemma adj_step (M : ZMat ι) (k : ℕ) :
    (recordOf M (k+1)).2 = (recordOf M (k+1)).1 • (1 : ZMat ι) + (recordOf M k).2 * M := by
  change layer (pencil M).adjugate (k+1) =
    M.charpolyRev.coeff (k+1) • (1 : ZMat ι) + layer (pencil M).adjugate k * M
  rw [←multiply_layer]
  ext i j
  simp only [layer,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [adj_entry,coeff_X_mul]

end
end BasisSampling.Program.Determinant
