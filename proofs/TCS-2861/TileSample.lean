import UniformImage

/-! A direct sample from one tile of the walk, with the right
conditional volume distribution. The numbering of the free axes
is arbitrary. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open MeasureTheory
variable {V : Square I p r}

def scatter (e : Axis I p r ≃ Fin d) (x : Vec d) : Vector I p r :=
  Spacings.sample x ∘ e

lemma scatter_uniform (e : Axis I p r ≃ Fin d) :
    MeasurePreserving (scatter e) (volume.restrict (Binary.unit d))
      (Spacings.uniform (simplex I p r)) := by
  have he : (fun x : Vec d => x ∘ e) ⁻¹' simplex I p r = Spacings.standard d := by
    ext x
    change ((∀ i, 0 ≤ x (e i)) ∧ ∑ i, x (e i) ≤ 1) ↔ _
    rw [Equiv.sum_comp e]
    exact and_congr (e.surjective.forall (p:=fun j => 0 ≤ x j)).symm Iff.rfl
  have h := Spacings.renumber_uniform e (compact_simplex I p r).measurableSet
  rw [he] at h
  exact h.comp (Spacings.sample_uniform d)

def place (τ : Admissible I p r) (V : Square I p r) (σ : Admissible I p r)
    (e : Axis I p r ≃ Fin d) (x : Vec d) :=
  V⁻¹.mulVec ((cellMap σ τ).mulVec (scatter e x))

theorem place_uniform (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ σ : Admissible I p r) (hn : V.det ≠ 0) (e : Axis I p r ≃ Fin d) :
    MeasurePreserving (place τ V σ e) (volume.restrict (Binary.unit d))
      (Spacings.uniform (tiles τ V σ)) := by
  have hc : (cellMap σ τ).det ≠ 0 :=
    abs_pos.mp ((jacobian hm hp hr σ τ).symm ▸ weight_pos hm hp hr σ.property)
  have hi : V⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hn
  rw [tiles,preimage_eq hn,cell_image hm hp hr]
  exact (Spacings.matrix_uniform _ hi _).comp
    ((Spacings.matrix_uniform _ hc _).comp (scatter_uniform e))

end Polar
end
end BasisSampling.Program
