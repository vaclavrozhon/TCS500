import RoundedVolume

/-! A concrete reversible walk on the full compatible order space.
The conductance and pointwise mixing estimates are now consequences
of the original matroid hypotheses. The analytic transition weights
do not by themselves supply transition counts or a machine. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry

def kernel (τ : Admissible I p r) (c : Choice I p r) :=
  cubeFlow (rounded τ (frame τ c)) (tiles τ (frame τ c)) (stationary I p r) (N p)

theorem flow (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) :
    Walk.Flow (stationary I p r) (kernel τ c) (inverseGap p : ℝ)⁻¹ := by
  have he : (inverseGap p : ℝ)⁻¹ = conduct (N p) := by
    simp [conduct,inverseGap,one_div]
  rw [he]
  refine cube_conductance (stationary_law hm hp hr) ?_ (shape hm hp hr τ c hn hs)
    (tiling hm hp hr τ hn) ?_ ?_
  · intro σ
    exact div_pos (weight_pos hm hp hr σ.property) (partition_pos hm hp hr)
  · have h : 1 ≤ N p := by unfold N; omega
    exact_mod_cast h
  · exact_mod_cast axis_size I p r

theorem walk_exists (hm : matroid I) (hp : Promised I p) :
    let r := chainOrder I p
    let τ := BitsDraw.ref I p r
    ∃ (k : ℕ) (c : Choice I p r), Updates τ k c ∧ k ≤ 3 * N p^2 ∧
      Walk.Flow (stationary I p r) (kernel τ c) (inverseGap p : ℝ)⁻¹ := by
  intro r τ
  have hr : MaxChain I p r := maximal_order hm hp
  obtain ⟨k,c,hc,hk,hn,hs,_⟩ := conditioning hm hp hr τ
  exact ⟨k,c,hc,hk,flow hm hp hr τ c hn hs⟩

theorem walk_accuracy (hm : matroid I) (hp : Promised I p) :
    let r := chainOrder I p
    let τ := BitsDraw.ref I p r
    let μ := stationary I p r
    ∃ c : Choice I p r, ∀ (v : Admissible I p r → ℝ), law v → ∀ q : ℕ,
      let ν := Walk.iterate μ (kernel τ c) v (stepsNeeded p q)
      let d := Walk.dyad q
      (∀ σ, |ν σ - μ σ| ≤ d * μ σ) ∧ law (residual μ ν d) ∧
        ∀ σ, (1-d)*ν σ + d * residual μ ν d σ = μ σ := by
  obtain ⟨_,c,_,_,h⟩ := walk_exists hm hp
  exact ⟨c,fun _ hv q => order_correction hm hp (maximal_order hm hp) h le_rfl hv q⟩

end Polar
end
end BasisSampling.Program
