import MatrixSize

/-! A common scale for all bit bounds. The multiplicative constant
in the exponent is independent of the particular matroid. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def Scale (m a x : ℕ) := x ≤ 2^(a*m^2)
namespace Scale
variable {m a b x y : ℕ}

lemma mono (h : Scale m a x) (hab : a ≤ b) : Scale m b x :=
  h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hab))

lemma weaken (h : Scale m a x) (hy : y ≤ x) : Scale m a y := hy.trans h

lemma expo (ha : x ≤ a*m^2) : Scale m a (2^x) :=
  Nat.pow_le_pow_right (by decide) ha

lemma small (hm : 1 ≤ m) (x : ℕ) : Scale m x x := by
  apply (@Nat.lt_two_pow_self x).le.trans
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by positivity))

lemma self (hm : 1 ≤ m) : Scale m 1 m := by
  exact (@Nat.lt_two_pow_self m).le.trans
    (Nat.pow_le_pow_right (by decide) (by nlinarith))

lemma zero : Scale m 0 0 := Nat.zero_le _
lemma one : Scale m 0 1 := Nat.one_le_two_pow

lemma mul (h : Scale m a x) (g : Scale m b y) : Scale m (a+b) (x*y) := by
  unfold Scale at *
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul h g

lemma add (hm : 1 ≤ m) (h : Scale m a x) (g : Scale m b y) :
    Scale m (max a b+1) (x+y) := by
  have hh : x+y ≤ 2^((max a b)*m^2) * 2 := by
    rw [Nat.mul_two]
    exact Nat.add_le_add (h.mono (le_max_left _ _)) (g.mono (le_max_right _ _))
  apply hh.trans
  rw [←pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (by nlinarith) _

lemma pow (h : Scale m a x) (k : ℕ) : Scale m (a*k) (x^k) := by
  unfold Scale at *
  rw [Nat.mul_right_comm a k,pow_mul]
  exact Nat.pow_le_pow_left h k

lemma transfer {l : ℕ} (h : Scale m a x) (hl : m ≤ 2*l) : Scale l (4*a) x := by
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hl 2)).trans_eq (by ring)
end Scale

end Polar
end
end BasisSampling.Program
