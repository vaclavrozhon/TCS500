import ComputeBits

/-! A closed bound on the size of the numerator and denominator.
For m inequalities and d variables the exponent in the size bound
is linear in m+d times d+1, including degenerate input regions. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

lemma one_step_budget (M N b y : ℕ) :
    2^N * (boundaryBudget M N y + boundaryBudget M N y + 1 + b + 1) + (b+1) + (N+1) ≤
    2^N * (4*2^M) * (y+(4*b+2+1)+(N+1)) := by
  let L := y+(4*b+2+1)+(N+1)
  have hM : M+1 ≤ 2^M := Nat.lt_two_pow_self
  have ht : boundaryBudget M N y ≤ 2^M*L :=
    Nat.mul_le_mul hM (by unfold L; omega)
  have hb : b+2 ≤ 2^M*L :=
    (show b+2 ≤ L by unfold L; omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hd : b+1+(N+1) ≤ 2^N*(2^M*L) :=
    ((show b+1+(N+1) ≤ L by unfold L; omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  calc
    _ ≤ 2^N * (3*(2^M*L)) + 2^N*(2^M*L) := by
      rw [Nat.add_assoc _ (b+1) (N+1)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hd
    _ = _ := by unfold L; ring

theorem budget_bound (M N n b : ℕ) :
    bitBudget M N n b + (b+1) + (N+1) ≤ 2^((N+M+4)*(n+1)) * (b+1) := by
  induction n generalizing b with
  | zero =>
    have h : N+1 ≤ 2^N := Nat.lt_two_pow_self
    have e : 2^N * 2 ≤ 2^((N+M+4)*(0+1)) := by
      rw [←pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [bitBudget]
    exact (show N*b+(b+1)+(N+1) ≤ (N+1)*2*(b+1) by nlinarith).trans
      (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 2 h).trans e))
  | succ n ih =>
    rw [bitBudget]
    refine (one_step_budget _ _ _ _).trans ?_
    have he := (ih (4*b+2)).trans (Nat.mul_le_mul_left _ (show 4*b+2+1 ≤ 4*(b+1) by omega))
    refine (Nat.mul_le_mul_left _ he).trans_eq ?_
    rw [Nat.mul_succ (N+M+4) (n+1),pow_add,pow_add _ (N+M) 4,pow_add _ N M]
    ring

theorem volume_bits {m b : ℕ} (p : RegionData n) (hm : p.card ≤ m) (hp : RowsAt b p) :
    Fits (2^((n+m+4)*(n+1)) * (b+1)) (volumeOf p) := by
  have h := compute_bits m n n b p [] hm (by simp) hp (by simp [FactorsAt])
  exact h.mono ((Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (budget_bound m n n b)))

end Compute
end BasisSampling.Geometry.Exact
