import DetTable

/-! A bit bound for each intermediate record used to compute a
determinant of a scaled frame, including a replacement frame. -/
namespace BasisSampling.Program.Determinant
noncomputable section
open Finset Polynomial
open scoped Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma record_bits {M : ZMat ι} {N : ℕ} (hd : Fintype.card ι ≤ N)
    (hM : Bounded M (2^(2*N))) (k : ℕ) :
    |(compute M k).1| ≤ 2^(4*N*k) ∧ Bounded (compute M k).2 (2^(4*N*k)) := by
  have h : (Fintype.card ι:ℤ)+1 ≤ 2^N := by
    exact_mod_cast (show Fintype.card ι + 1 ≤ 2^N from
      (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self)
  have he : ((Fintype.card ι+1:ℤ)^2 * 2^(2*N))^k ≤ 2^(4*N*k) := by
    rw [pow_mul (2:ℤ) (4*N) k]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 4*N = N*2 + 2*N by omega,pow_add,pow_mul (2:ℤ) N 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
  have hu := record_bound (by positivity) hM k
  rw [compute_eq]
  exact ⟨hu.1.trans he,fun i j => (hu.2 i j).trans he⟩

end
end BasisSampling.Program.Determinant
