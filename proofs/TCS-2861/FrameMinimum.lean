import IntegerDet

/-! A polynomial budget for the two signed minimizations attached
to each coordinate of the frame. The decision for each sign uses
one minimizer even when several subsets attain the same value. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def budget (p : Fin n → ℚ) := 3 * N p ^ 2 + 2*N p + 2

lemma test_size (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (j : Axis I p r) {s : ℤ} (hs : |s| = 1) :
    Size (testZ O τ c j s) (budget p) := by
  intro S
  let M := (2:ℝ)^(3*N p^2)
  let D := (2:ℝ)^(2*N p)
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have h1 := det_budget _ (int_entry hm hp τ c)
  have h2 := det_budget _ (replaced_entry hm ho hp τ c j S)
  have h3 : (Program.denom p:ℝ) ≤ D := (denom_budget p).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs' : |(s:ℝ)| = 1 := by exact_mod_cast hs
  rw [testZ,detZ_eq,detZ_eq,Int.cast_sub]
  simp only [Int.cast_mul,Int.cast_abs,Int.cast_natCast,Int.cast_ofNat]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_mul ((s:ℝ) * _),abs_mul (s:ℝ),hs',one_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ))]
  have hh : 2 * |((intFrame τ c).det:ℝ)| ≤ 2*M :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  refine (add_le_add (mul_le_mul hh (slackZ_budget hm ho hp S)
    (abs_nonneg _) (by positivity)) (mul_le_mul h3 h2 (abs_nonneg _) hD)).trans ?_
  rw [budget,pow_add,pow_add]
  change 2*M*D + D*M ≤ M*D*2^2
  nlinarith [mul_nonneg hM hD]

def witness (O : Subsets n → Bool) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (s : ℤ) := minimize (testZ O τ c j s) (budget p)

theorem witness_le (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) (τ : Admissible I p r)
    (c : Choice I p r) (j : Axis I p r) {s : ℤ} (hs : |s| = 1) (S : Subsets n) :
    testValue τ (frame τ c) j (s:ℝ) (witness O τ c j s) ≤ testValue τ (frame τ c) j (s:ℝ) S :=
  scaled_min (mul_pos (by exact_mod_cast denom_pos p : (0:ℝ) < Program.denom p)
    (factors_pos hm ho hp hr c)) (submodular_test hm _ _ _ _)
    (testZ_eq hm ho hp hr τ c j s) hn (test_size hm ho hp τ c j hs) S

end
end BasisSampling.Program.Minimize
