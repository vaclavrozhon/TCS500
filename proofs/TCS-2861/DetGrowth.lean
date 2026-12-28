import DetAlgorithm

/-! Bit growth in the determinant loop. From an entry bound S on
the current state and T on the input, multiplication costs a factor
dT and taking the trace costs another factor d. -/
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Bounded (A : ZMat ι) (S : ℤ) := ∀ i j, |A i j| ≤ S

omit [DecidableEq ι] in
lemma mul_bound {U M : ZMat ι} {S T : ℤ} (hs : 0 ≤ S)
    (hu : Bounded U S) (hm : Bounded M T) :
    Bounded (U * M) (Fintype.card ι * (S*T)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (a : ι) (_ : a ∈ univ) : |U i a * M a j| ≤ S*T := by
    rw [abs_mul]
    exact mul_le_mul (hu i a) (hm a j) (abs_nonneg _) hs
  simpa using sum_le_sum h

omit [DecidableEq ι] in
lemma trace_bound {U : ZMat ι} {T : ℤ} (hu : Bounded U T) :
    |U.trace| ≤ Fintype.card ι * T := by
  rw [Matrix.trace]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=univ) (fun i _ => hu i i)

lemma coeff_bound {M : ZMat ι} {S T : ℤ} {k : ℕ} (hs : 0 ≤ S)
    (hu : Bounded (recordOf M k).2 S) (hm : Bounded M T) :
    |(recordOf M (k+1)).1| ≤ Fintype.card ι * (Fintype.card ι * (S*T)) := by
  have hh := congrArg abs (trace_step M k)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (k:ℤ)+1)] at hh
  refine le_trans ?_ (hh.le.trans (trace_bound (mul_bound hs hu hm)))
  exact le_mul_of_one_le_right (abs_nonneg _) (by omega)

lemma next_bound {M : ZMat ι} {S T : ℤ} {k : ℕ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hu : Bounded (recordOf M k).2 S) (hm : Bounded M T) :
    let U := (Fintype.card ι + 1:ℤ)^2 * T
    |(recordOf M (k+1)).1| ≤ S*U ∧ Bounded (recordOf M (k+1)).2 (S*U) := by
  let d : ℤ := Fintype.card ι
  have hd : 0 ≤ d := by unfold d; positivity
  have hh : d*(d*(S*T)) + d*(S*T) ≤ S*((d+1)^2*T) := by
    have hu : 0 ≤ (d+1)*(S*T) := by positivity
    linarith
  have hc := coeff_bound hs hu hm
  refine ⟨hc.trans ((le_add_of_nonneg_right (by positivity : 0 ≤ d*(S*T))).trans hh),?_⟩
  intro i j
  rw [adj_step,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine (abs_add_le _ _).trans ((add_le_add ?_ (mul_bound hs hu hm i j)).trans hh)
  rw [Matrix.one_apply]
  split
  · simpa using hc
  · simp only [mul_zero,abs_zero]
    positivity

lemma record_bound {M : ZMat ι} {T : ℤ} (ht : 0 ≤ T) (hm : Bounded M T) (k : ℕ) :
    let S := ((Fintype.card ι + 1:ℤ)^2 * T)^k
    |(recordOf M k).1| ≤ S ∧ Bounded (recordOf M k).2 S := by
  induction k with
  | zero =>
    rw [record_start]
    constructor
    · simp
    · intro i j
      simp only [Matrix.one_apply,pow_zero]
      split <;> simp
  | succ k ih =>
    simp only [pow_succ]
    exact next_bound (by positivity) ht ih.2 hm

end
end BasisSampling.Program.Determinant
