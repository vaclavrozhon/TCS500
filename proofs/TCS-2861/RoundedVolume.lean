import TileFlow

/-! Changing coordinates of the entire order partition by the same
invertible matrix. Only ratios of volumes enter the transition law. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry
variable {V : Square I p r}

def tiles (τ : Admissible I p r) (V : Square I p r) (σ : Admissible I p r) :=
  V.mulVec ⁻¹' cell σ τ

lemma preimage_eq (hn : V.det ≠ 0) (A : Set (Vector I p r)) :
    V.mulVec ⁻¹' A = V⁻¹.mulVec '' A := by
  ext x
  constructor
  · intro hx
    refine ⟨V.mulVec x,hx,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  · rintro ⟨y,hy,rfl⟩
    rw [Set.mem_preimage,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
    exact hy

lemma preimage_compact (hn : V.det ≠ 0) {A : Set (Vector I p r)} (ha : IsCompact A) :
    IsCompact (V.mulVec ⁻¹' A) := by
  rw [preimage_eq hn]
  exact ha.image (Matrix.toLin' V⁻¹).continuous_of_finiteDimensional

lemma preimage_volume (hn : V.det ≠ 0) (A : Set (Vector I p r)) :
    vol (V.mulVec ⁻¹' A) = |(V⁻¹).det| * vol A := by
  rw [preimage_eq hn,vol,measureReal_def,image_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

lemma convex_cell (σ τ : Admissible I p r) : Convex ℝ (cell σ τ) := by
  intro x hx y hy a b ha hb he
  refine ⟨convex_body τ hx.1 hy.1 ha hb he,fun i => ?_⟩
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))

lemma zero_cell (σ τ : Admissible I p r) : 0 ∈ cell σ τ := by
  constructor
  · intro υ
    simp [eval]
  · intro i
    simp

lemma tiling (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (hn : V.det ≠ 0) :
    Geometry.Partition (tiles τ V) (rounded τ V) (stationary I p r) := by
  refine ⟨⟨fun σ => preimage_compact hn (compact_cell hm hp hr σ τ),?_⟩,?_,?_,?_,?_⟩
  · intro σ υ hne
    change volume ((V.mulVec ⁻¹' cell σ τ) ∩ (V.mulVec ⁻¹' cell υ τ)) = 0
    have hz : volume (cell σ τ ∩ cell υ τ) = 0 := overlap_null hm hp τ hne
    rw [←Set.preimage_inter,preimage_eq hn,image_volume,hz,mul_zero]
  · rw [rounded,cover hm hp]
    simp [Set.preimage_iUnion,unionOf,tiles]
  · exact fun σ => (convex_cell σ τ).linear_preimage (Matrix.toLin' V)
  · intro σ
    simp [tiles,zero_cell]
  · intro σ
    rw [tiles,rounded,preimage_volume hn,preimage_volume hn,vol,vol,volume_cell hm hp hr,
      volume_body hm hp hr,stationary,orderLaw]
    have h := (partition_pos hm hp hr).ne'
    field_simp

lemma shape (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) : Shape (rounded τ (frame τ c)) := by
  have hc : IsCompact (rounded τ (frame τ c)) :=
    preimage_compact hn (compact_body hm hp hr τ)
  exact ⟨hc,(positive_simplex I p r).trans_le
    (measureReal_mono (inner hm hp hr τ c) hc.measure_ne_top),
    convex_rounded _ _,fun _ hx => outer hm hp hr τ hn hs hx,
    fun _ hz h => inner hm hp hr τ c ⟨hz,h⟩⟩

end Polar
end
end BasisSampling.Program
