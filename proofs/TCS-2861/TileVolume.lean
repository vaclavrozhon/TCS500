import TileBudget

/-! Computing a tile's volume after numbering the free coordinates.
Any enumeration gives the same answer, including in dimension zero. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}
variable {ι : Type} [Fintype ι]

theorem volume_renumber (e : ι ≃ Fin n) (p : RegionData n) (hp : caged p)
    {A : Set (Space ι)} (ha : MeasurableSet A)
    (he : ∀ x : Vec n, x ∈ feasible p ↔ x ∘ e ∈ A) :
    (volumeOf p:ℝ) = vol A := by
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hm : MeasurePreserving g.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm
  have h : feasible p = g.symm ⁻¹' A := Set.ext he
  rw [volumeOf_eq p hp,h,vol,vol,measureReal_def,measureReal_def,
    hm.measure_preimage ha.nullMeasurableSet]

lemma pull_volume {A B : Set (Space ι)} (ha : IsCompact A) (hb : IsCompact B)
    (c : Space ι) (r : ℝ) :
    MeasurableSet (pullPairs A B c r) ∧ vol (pullPairs A B c r) = transfer A B c r := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  have he : MeasurePreserving e volume (productVolume ι) :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℝ)).symm
  have hk := (pairs_compact ha hb c r).measurableSet
  refine ⟨hk.preimage e.measurable,?_⟩
  change (volume (e ⁻¹' pairs A B c r)).toReal = _
  rw [he.measure_preimage hk.nullMeasurableSet]
  rfl
end Compute
end BasisSampling.Geometry.Exact

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
variable (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (σ : Admissible I p r)

def tileQ := volumeOf (tileData τ c e σ)

lemma tileQ_eq (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    (tileQ τ c e σ:ℝ) = vol (tiles τ (frame τ c) σ) := by
  refine volume_renumber e _ ?_ ((tiling hm hp hr τ hn).compact σ).measurableSet
    (tile_correct τ c e σ hm hp)
  intro x hx j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact within_box τ c e σ hm hp hr hn hs hx i

lemma tileQ_size (hm : matroid I) (hp : Promised I p) :
    Fits (2^((d+(d+1)+4)*(d+1))*(tileBudget (N p)+1)) (tileQ τ c e σ) := by
  have hc : Fintype.card (Axis I p r) = d := (Fintype.card_congr e).trans (Fintype.card_fin d)
  exact volume_bits _ (hc ▸ tile_count τ c e σ) (tile_size hm hp τ c e σ)

end Polar
end
end BasisSampling.Program
