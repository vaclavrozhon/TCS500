import DetGrowth

/-! Eager matrix storage for the determinant algorithm. In each
round store the product once, then add a scalar to its diagonal.
The order of the enumeration used to store the rows is irrelevant. -/
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {d : ℕ}

abbrev Rows (d : ℕ) := Vector (Vector ℤ d) d

def save (M : ZMat (Fin d)) : Rows d :=
  Vector.ofFn fun i => Vector.ofFn (M i)

def read (r : Rows d) : ZMat (Fin d) :=
  Matrix.of fun i j => r[i.val][j.val]

@[simp] lemma read_save (M : ZMat (Fin d)) : read (save M) = M := by
  ext i j
  simp [read,save]

def stage (M : Rows d) (k : ℕ) (u : ℤ × Rows d) : ℤ × Rows d :=
  let B := save (read u.2 * read M)
  let c := (-(read B).trace) / ((k:ℤ)+1)
  (c,save (c • (1 : ZMat (Fin d)) + read B))

def store (x : ℤ × ZMat (Fin d)) := (x.1,save x.2)

lemma stage_ok (M : ZMat (Fin d)) (k : ℕ) (x : ℤ × ZMat (Fin d)) :
    stage (save M) k (store x) = store (tick M k x) := by
  simp only [stage,store,read_save,tick]

def iterate (M : Rows d) : ℕ → ℕ → ℤ × Rows d → ℤ × Rows d
  | 0, _, x => x
  | l+1, k, x => iterate M l (k+1) (stage M k x)

lemma iterate_ok (M : ZMat (Fin d)) (l k : ℕ) :
    iterate (save M) l k (store (compute M k)) = store (compute M (k+l)) := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    rw [iterate,stage_ok,←compute,ih,show k+1+l = k+l.succ by omega]

def tableDet (M : ZMat (Fin d)) : ℤ :=
  (-1)^d * (iterate (save M) d 0 (1,save 1)).1

lemma tableDet_eq (M : ZMat (Fin d)) : tableDet M = M.det := by
  have hh := iterate_ok M d 0
  rw [zero_add] at hh
  rw [tableDet,show ((1:ℤ),save (1:ZMat (Fin d))) = store (compute M 0) from rfl,hh,
    ←value_eq,value,Fintype.card_fin]
  rfl

def enumerated (e : Fin d ≃ ι) (M : ZMat ι) := tableDet (M.submatrix e e)

theorem enumerated_eq (e : Fin d ≃ ι) (M : ZMat ι) : enumerated e M = M.det := by
  rw [enumerated,tableDet_eq,Matrix.det_submatrix_equiv_self]

end
end BasisSampling.Program.Determinant
