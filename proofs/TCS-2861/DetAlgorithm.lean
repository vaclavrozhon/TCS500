import DetCoefficients

/-! Compute the determinant by one integer matrix multiplication
per coefficient. Each division in the algorithm is exact. The empty
matrix goes through zero iterations and returns one. -/
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def tick (M : ZMat ι) (k : ℕ) (u : ℤ × ZMat ι) : ℤ × ZMat ι :=
  let B := u.2 * M
  let c := (-B.trace) / ((k:ℤ)+1)
  (c,c • (1 : ZMat ι) + B)

def compute (M : ZMat ι) : ℕ → ℤ × ZMat ι
  | 0 => (1,1)
  | k+1 => tick M k (compute M k)

lemma division (M : ZMat ι) (k : ℕ) :
    (-((recordOf M k).2 * M).trace) / ((k:ℤ)+1) = (recordOf M (k+1)).1 := by
  rw [←trace_step,Int.mul_ediv_cancel]
  omega

lemma tick_eq (M : ZMat ι) (k : ℕ) :
    tick M k (recordOf M k) = recordOf M (k+1) := by
  simp only [tick,division,←adj_step]

lemma compute_eq (M : ZMat ι) (k : ℕ) : compute M k = recordOf M k := by
  induction k with
  | zero => rw [record_start]; rfl
  | succ k ih => rw [compute,ih,tick_eq]

def value (M : ZMat ι) : ℤ :=
  (-1) ^ Fintype.card ι * (compute M (Fintype.card ι)).1

theorem value_eq (M : ZMat ι) : value M = M.det := by
  rw [value,compute_eq,Matrix.det_eq_sign_charpoly_coeff]
  change (-1:ℤ) ^ Fintype.card ι * M.charpolyRev.coeff (Fintype.card ι) = _
  rw [←Matrix.reverse_charpoly]
  simp [Polynomial.coeff_reverse,Matrix.charpoly_natDegree_eq_dim]

end
end BasisSampling.Program.Determinant
