import StateBounds

/-! Polynomial bit budgets for the stored state and the unrounded
normal. This includes all scheduled updates after an optimum is hit. -/
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
open _root_.BasisSampling.Geometry.Ellipsoid.Frame

def stateBits (n k : ℕ) := n + 1 + growth n * k

lemma within_mono {E : Frame n} {S T : ℕ} (h : Within E S) (hle : S ≤ T) :
    Within E T := by
  have hc : (S:ℤ) ≤ T := by exact_mod_cast hle
  exact ⟨h.1.trans hle,fun i => (h.2.1 i).trans hc,fun i j => (h.2.2 i j).trans hc⟩

theorem state_bound (o : Frame n → Fin n → ℤ) (k : ℕ) :
    Within (run o k) (2^stateBits n k) := by
  have h : Within (run o k) ((n+1)*growth n ^ k) := by
    induction k with
    | zero => rw [run,pow_zero,mul_one]; exact start_within n
    | succ k ih => rw [run,pow_succ,←mul_assoc]; exact next_within ih _
  refine within_mono h ?_
  rw [stateBits,pow_add,pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

lemma normal_bound (o : Frame n → Fin n → ℤ) (k B : ℕ)
    (a : Fin n → ℤ) (ha : ∀ i, |a i| ≤ (2:ℤ)^B) (j : Fin n) :
    |(run o k).normal a j| ≤ (2:ℤ)^(n+B+stateBits n k) := by
  have h (i : Fin n) : |a i| ≤ ((2^B:ℕ):ℤ) := by simpa using ha i
  have hu := sum_bound h (fun i => (state_bound o k).2.2 i j)
  refine hu.trans ?_
  norm_cast
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl) le_rfl

end
end BasisSampling.Geometry.Ellipsoid

open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

lemma oracle_bound {B : ℕ} (hb : Size f B) (E : Frame n) (i : Fin n) :
    |oracle f E i| ≤ (2:ℤ)^(B+1) := by
  have hu (S : Subsets n) : |f S| ≤ (2:ℤ)^B := by exact_mod_cast hb S
  unfold oracle
  split
  · have hh : (1:ℤ) ≤ 2^(B+1) := one_le_pow₀ (by decide)
    unfold coordinateCut
    split <;> try split
    all_goals simp <;> omega
  · unfold gradient
    rw [pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (hu _) (hu _))

theorem query_bound {B : ℕ} (hb : Size f B) (k : ℕ) (j : Fin n) :
    let E := run (oracle f) k
    |E.normal (oracle f E) j| ≤ (2:ℤ)^(n+(B+1)+stateBits n k) :=
  normal_bound _ _ (B+1) _ (oracle_bound hb _) _

end
end BasisSampling.Program.Minimize
