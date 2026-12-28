import CellTies
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The overlap of two distinct cells is a null set. All volumes use
the same gap coordinates, those of the fixed reference order τ. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory

lemma tie_null (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (j : Axis I p r) :
    volume {x : Vector I p r | (transform σ τ).mulVec x j = 0} = 0 := by
  let f : Vector I p r →ₗ[ℝ] ℝ := (LinearMap.proj j).comp (Matrix.toLin' (transform σ τ))
  change volume (LinearMap.ker f : Set (Vector I p r)) = 0
  apply Measure.addHaar_submodule
  intro he
  let x : Vector I p r := (transform τ σ).mulVec (fun _ => 1)
  have hz : x ∈ LinearMap.ker f := he.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ _))
  change (transform σ τ).mulVec x j = 0 at hz
  unfold x at hz
  rw [Matrix.mulVec_mulVec,inverse hm hp,Matrix.one_mulVec] at hz
  exact one_ne_zero hz

theorem overlap_null (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r)
    {σ υ : Admissible I p r} (hne : σ ≠ υ) :
    AEDisjoint volume (cell σ τ) (cell υ τ) := by
  apply measure_mono_null _ (measure_iUnion_null (tie_null hm hp σ τ))
  rintro x ⟨hx,hy⟩
  apply Set.mem_iUnion.mpr
  by_contra ht
  apply hne
  apply sort_unique σ υ (score τ x)
  · rw [←coordinates hm hp]
    exact fun j => lt_of_le_of_ne (hx.2 j) fun h => ht ⟨j,h.symm⟩
  · rw [←coordinates hm hp]
    exact hy.2

lemma image_volume (M : Matrix (Axis I p r) (Axis I p r) ℝ) (s : Set (Vector I p r)) :
    volume (M.mulVec '' s) = ENNReal.ofReal |M.det| * volume s := by
  rw [←LinearMap.det_toLin']
  exact Measure.addHaar_image_linearMap volume (Matrix.toLin' M) s

end Polar
end
end BasisSampling.Program
