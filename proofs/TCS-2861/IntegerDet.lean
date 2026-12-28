import IntegerTest

/-! The integer test uses matrices with entries of magnitude at
most 2^(2N). Determinants therefore have polynomial bit length
even when the current frame is poorly conditioned. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

lemma slackZ_budget (hm : matroid I) (ho : Agrees O I) (hp : Promised I p) (S : Subsets n) :
    |(slackZ O p S:ℝ)| ≤ 2 ^ (2*N p) := by
  rw [slackZ_eq hm ho,abs_mul,abs_of_nonneg (slack_nonneg hm hp _),
    abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ)),two_mul,pow_add]
  refine mul_le_mul (denom_budget p) ((slack_le hp _).trans ?_)
    (slack_nonneg hm hp _) (by positivity)
  linarith [dim_budget p]

lemma int_entry (hm : matroid I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    |(intFrame τ c i j:ℝ)| ≤ 2 ^ (2*N p) := by
  have he : (intTransform τ (c j).1 i (c j).2:ℝ) = transform τ (c j).1 i (c j).2 := by
    rw [←int_map]; rfl
  change |(((Program.denom p:ℤ)*intTransform τ (c j).1 i (c j).2:ℤ):ℝ)| ≤ _
  rw [Int.cast_mul,Int.cast_natCast,he,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ))]
  refine (mul_le_of_le_one_right (by positivity) (transform_bound hm hp _ _ _ _)).trans
    ((denom_budget p).trans ?_)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma ray_budget (τ : Admissible I p r) (S : Subsets n) (i : Axis I p r) :
    |(rayZ τ S i:ℝ)| ≤ 1 := by
  have hh (k : ℕ) : bitAt τ.val S k = 0 ∨ bitAt τ.val S k = 1 := by
    unfold bitAt
    split_ifs <;> simp
  unfold rayZ
  rcases hh (i.val-1) with h|h <;> rcases hh i.val with u|u <;> rw [h,u] <;> norm_num

lemma replaced_entry (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (j : Axis I p r) (S : Subsets n)
    (i k : Axis I p r) :
    |(replaced O τ c j S i k:ℝ)| ≤ 2 ^ (2*N p) := by
  rw [replaced,Matrix.updateCol_apply]
  split
  · rw [Int.cast_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ray_budget _ _ _)).trans
      (slackZ_budget hm ho hp _)
  · exact int_entry hm hp _ _ _ _

lemma det_budget (Z : ZMat I p r)
    (hZ : ∀ i j, |(Z i j:ℝ)| ≤ 2 ^ (2*N p)) :
    |(Z.det:ℝ)| ≤ 2 ^ (3*N p ^ 2) := by
  let d := Fintype.card (Axis I p r)
  have hd : d ≤ N p := axis_size _ _ _
  have hb : (d:ℝ) ≤ 2 ^ N p := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self (n:=N p)).le
  have hf : (Nat.factorial d:ℝ) ≤ 2 ^ (N p ^ 2) := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hb d).trans (pow_bound hd))
    exact_mod_cast Nat.factorial_le_pow d
  have h := Matrix.det_le (A:=(Int.castRingHom ℝ).mapMatrix Z)
    (abv:=AbsoluteValue.abs) (x:=(2:ℝ) ^ (2*N p)) hZ
  rw [nsmul_eq_mul,← RingHom.map_det] at h
  refine h.trans ?_
  rw [show 3*N p ^ 2 = N p^2 + (N p^2 + N p^2) by ring,pow_add,pow_add,
    two_mul,pow_add,mul_pow]
  exact mul_le_mul hf (mul_self_le_mul_self (by positivity) (pow_bound hd))
    (by positivity) (by positivity)

end
end BasisSampling.Program.Minimize
