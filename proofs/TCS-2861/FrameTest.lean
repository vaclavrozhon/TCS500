import Rays

/-! A local test for conditioning. If no single column replacement
more than doubles the absolute determinant, the rounded body is
contained in the cube of radius two. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def Stable (τ : Admissible I p r) (V : Square I p r) :=
  ∀ (i : Axis I p r) (σ : Admissible I p r) (j : Axis I p r),
    |(V.updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |V.det|

lemma replacement (τ : Admissible I p r) (c : Choice I p r)
    (i : Axis I p r) (σ : Admissible I p r) (j : Axis I p r) :
    frame τ (Function.update c i (σ,j)) = (frame τ c).updateCol i ((cellMap σ τ).col j) := by
  ext a b
  rw [Matrix.updateCol_apply]
  by_cases h : b = i
  · subst b
    simp [frame,Matrix.col]
  · simp [frame,h]

def cofactor (V : Square I p r) (i : Axis I p r) : Vector I p r →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp V.cramer

lemma cofactor_value (V : Square I p r) (i : Axis I p r) (x : Vector I p r) :
    cofactor V i x = (V.updateCol i x).det := Matrix.cramer_apply V x i

lemma cofactor_domain (V : Square I p r) (i : Axis I p r) (x : Vector I p r) :
    cofactor V i (V.mulVec x) = V.det * x i := by
  change V.cramer (V.mulVec x) i = _
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem outer (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) {V : Square I p r} (hn : V.det ≠ 0) (hs : Stable τ V)
    {x : Vector I p r} (hx : x ∈ rounded τ V) (i : Axis I p r) : |x i| ≤ 2 := by
  have hy : V.mulVec x ∈ body τ := hx
  rw [cover hm hp,Set.mem_iUnion] at hy
  obtain ⟨σ,hσ⟩ := hy
  rw [cell_image hm hp hr] at hσ
  obtain ⟨z,hz,he⟩ := hσ
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
  rw [mul_comm,←abs_mul,←cofactor_domain,←he]
  have hu (j : Axis I p r) :
      |cofactor V i ((cellMap σ τ).col j)| ≤ 2 * |V.det| := by
    rw [cofactor_value]
    exact hs i σ j
  apply abs_le.mpr
  constructor
  · apply neg_le.mpr
    exact mix_upper _ (-(cofactor V i)) (by positivity)
      (fun j => neg_le.mpr (abs_le.mp (hu j)).1) hz
  · exact mix_upper _ _ (by positivity) (fun j => (abs_le.mp (hu j)).2) hz

end Polar
end
end BasisSampling.Program
