import BoxAssembly
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! The multiplicative Brunn–Minkowski inequality for compact sets,
in the precise form used in the cut argument. The auxiliary margin
in the finite-cut proof vanishes by continuity of volume from above. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

theorem compact_image_bound (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (h : ∀ x ∈ A, ∀ y ∈ B, blend a b x y ∈ C) :
    vol A ^ a * vol B ^ b ≤ vol C := by
  have hn := tendsto_measure_cthickening_of_isClosed (μ:=volume)
    ⟨1,one_pos,(hC.cthickening (r:=1)).measure_ne_top⟩ hC.isClosed
  have hl : Tendsto (fun r => vol (Metric.cthickening r C)) (𝓝[>] 0) (𝓝 (vol C)) :=
    ((ENNReal.tendsto_toReal hC.measure_ne_top).comp hn).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  obtain ⟨D,hD⟩ := finite_cuts hA hd'
  obtain ⟨E,hE⟩ := finite_cuts hB hd'
  apply by_cuts ha hb he hd'.le hA hB hC.cthickening hD hE
  intro x hx y hy z hz _ _
  exact Metric.mem_cthickening_of_dist_le z _ _ _ (h x hx y hy) hz

def combination (a b : ℝ) (A B : Set (Space ι)) :=
  (fun p : Space ι × Space ι => blend a b p.1 p.2) '' (A ×ˢ B)

omit [Fintype ι] in
lemma combination_compact (hA : IsCompact A) (hB : IsCompact B) (a b : ℝ) :
    IsCompact (combination a b A B) := by
  apply (hA.prod hB).image
  exact continuous_pi fun i =>
    (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply i).comp continuous_snd))

theorem brunn_minkowski (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) :
    vol A ^ a * vol B ^ b ≤ vol (combination a b A B) :=
  compact_image_bound ha hb he hA hB (combination_compact hA hB a b)
    fun x hx y hy => ⟨(x,y),⟨hx,hy⟩,rfl⟩

end
end BasisSampling.Geometry
