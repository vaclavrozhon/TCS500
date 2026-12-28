import Minimum

/-! A bound on the number of bits in each integer in the stored
ellipsoid. Coarsening the normal before updating the state makes
the bound independent of the magnitudes of the objective values. -/
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
open Finset

def entry (n : ℕ) := (precision n ^ 2 + 4) * (inner n + precision n ^ 2)

def growth (n : ℕ) := factor n + stride n * n * precision n + n * entry n

lemma rank_bound (w : Fin n → ℤ) (i j : Fin n) :
    |rankOne w i j| ≤ (entry n : ℤ) := by
  simp only [rankOne,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,
    smul_eq_mul,entry]
  push_cast
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (precision n:ℤ)^2 + 4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.one_apply]
    split <;> simp
  · rw [abs_mul,pow_two]
    exact mul_le_mul (coarse_bound w i) (coarse_bound w j) (abs_nonneg _) (by positivity)

lemma sum_bound {S T : ℕ} {u v : Fin n → ℤ}
    (hu : ∀ i, |u i| ≤ (S : ℤ)) (hv : ∀ i, |v i| ≤ (T : ℤ)) :
    |∑ i, u i * v i| ≤ ((n*S*T : ℕ) : ℤ) := by
  have hh (i : Fin n) (_ : i ∈ Finset.univ) : |u i * v i| ≤ (S:ℤ)*T := by
    rw [abs_mul]
    exact mul_le_mul (hu i) (hv i) (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans ?_)
  simp [mul_assoc]

namespace Frame

def Within (E : Frame n) (S : ℕ) :=
  E.d ≤ S ∧ (∀ i, |E.b i| ≤ (S:ℤ)) ∧ ∀ i j, |E.A i j| ≤ (S:ℤ)

lemma start_within (n : ℕ) : Within (start n) (n+1) := by
  refine ⟨by simp [start],by simp [start]; intros; positivity,?_⟩
  intro i j
  simp only [start,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp
  positivity

lemma next_within {E : Frame n} {S : ℕ} (h : Within E S) (a : Fin n → ℤ) :
    Within (E.next a) (S * growth n) := by
  refine ⟨Nat.mul_le_mul h.1 (by unfold growth; omega),?_,?_⟩
  · intro i
    let w := E.normal a
    have hu := sum_bound (h.2.2 i) (coarse_bound w)
    change |(factor n:ℤ) * E.b i - (stride n:ℤ) * (∑ j, E.A i j * coarse w j)| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,Int.abs_natCast,Int.abs_natCast]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.2.1 i) (by positivity : (0:ℤ) ≤ factor n))
      (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℤ) ≤ stride n))).trans ?_
    unfold growth
    push_cast
    rw [mul_add]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · intro i j
    simp only [next,Matrix.mul_apply]
    refine (sum_bound (h.2.2 i) (fun k => rank_bound (E.normal a) k j)).trans ?_
    norm_cast
    unfold growth
    rw [mul_add]
    exact le_add_of_nonneg_of_le (Nat.zero_le _) (le_of_eq (by ring))

end Frame
end
end BasisSampling.Geometry.Ellipsoid
