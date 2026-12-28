import VolumeLaw

/-! Rounding in simultaneous gap coordinates. A candidate frame takes
one column from an arbitrary compatible cell for each free position.
It need not be the frame of a single cell. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

abbrev Square (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Matrix (Axis I p r) (Axis I p r) ℝ
abbrev Choice (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Axis I p r → Admissible I p r × Axis I p r

def frame (τ : Admissible I p r) (c : Choice I p r) : Square I p r :=
  Matrix.of (fun i j => cellMap (c j).1 τ i (c j).2)

def rounded (τ : Admissible I p r) (V : Square I p r) :=
  V.mulVec ⁻¹' body τ

lemma mix_linear (V : Square I p r) (f : Vector I p r →ₗ[ℝ] ℝ) (x : Vector I p r) :
    f (V.mulVec x) = ∑ j, f (V.col j) * x j := by
  have he : V.mulVec x = ∑ j, x j • V.col j := by
    funext i
    rw [Finset.sum_apply]
    simp [Matrix.mulVec,dotProduct,Matrix.col,mul_comm]
  rw [he,map_sum]
  simp [mul_comm]

lemma mix_upper (V : Square I p r) (f : Vector I p r →ₗ[ℝ] ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ j, f (V.col j) ≤ b)
    {x : Vector I p r} (hx : x ∈ simplex I p r) : f (V.mulVec x) ≤ b := by
  rw [mix_linear]
  calc
    _ ≤ ∑ j, b*x j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hf j) (hx.1 j)
    _ = b * ∑ j, x j := (mul_sum _ _ _).symm
    _ ≤ b := mul_le_of_le_one_right hb hx.2

def support (τ υ : Admissible I p r) : Vector I p r →ₗ[ℝ] ℝ where
  toFun := eval τ (normal υ)
  map_add' x y := by simp [eval,mul_add,sum_add_distrib]
  map_smul' c x := by simp [eval,mul_sum, mul_left_comm]

lemma vertex_mem (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (j : Axis I p r) :
    (cellMap σ τ).col j ∈ body τ := by
  rw [←Matrix.mulVec_single_one]
  apply (in_cell hm hp hr σ τ ?_).1
  constructor
  · intro i
    simp [Pi.single_apply]
    split <;> norm_num
  · simp [Pi.single_apply]

theorem inner (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) :
    simplex I p r ⊆ rounded τ (frame τ c) := by
  intro x hx υ
  apply mix_upper (frame τ c) (support τ υ) zero_le_one _ hx
  intro j
  exact vertex_mem hm hp hr (c j).1 τ (c j).2 υ

theorem convex_body (τ : Admissible I p r) : Convex ℝ (body τ) := by
  intro x hx y hy a b ha hb he υ
  change support τ υ (a • x + b • y) ≤ 1
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h₁ : support τ υ x ≤ 1 := hx υ
  have h₂ : support τ υ y ≤ 1 := hy υ
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]

theorem convex_rounded (τ : Admissible I p r) (V : Square I p r) :
    Convex ℝ (rounded τ V) :=
  (convex_body τ).linear_preimage (Matrix.toLin' V)

end Polar
end
end BasisSampling.Program
