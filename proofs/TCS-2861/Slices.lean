import MaximalOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.MeanInequalities

/-! Coordinate cuts of arbitrary compact sets. Volume varies
continuously with the cut because coordinate hyperplanes are null. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]

abbrev Space (ι : Type) := ι → ℝ
abbrev vol (s : Set (Space ι)) := volume.real s
def lower (A : Set (Space ι)) (i : ι) (t : ℝ) := A ∩ {x | x i ≤ t}
def upper (A : Set (Space ι)) (i : ι) (t : ℝ) := A ∩ {x | t ≤ x i}
variable {A : Set (Space ι)}

omit [Fintype ι] in
lemma lower_compact (ha : IsCompact A) (i : ι) (t : ℝ) : IsCompact (lower A i t) :=
  ha.inter_right (isClosed_le (continuous_apply i) continuous_const)
omit [Fintype ι] in
lemma upper_compact (ha : IsCompact A) (i : ι) (t : ℝ) : IsCompact (upper A i t) :=
  ha.inter_right (isClosed_le continuous_const (continuous_apply i))

lemma plane_null (i : ι) (t : ℝ) : volume {x : Space ι | x i = t} = 0 := by
  rw [←measure_preimage_add_right volume (fun _ => t)]
  have he : (fun x : Space ι => x + (fun _ => t)) ⁻¹' {x | x i = t} =
      (LinearMap.ker (LinearMap.proj i : Space ι →ₗ[ℝ] ℝ) : Set (Space ι)) := by
    ext x
    simp [LinearMap.mem_ker]
  rw [he]
  apply Measure.addHaar_submodule
  intro h
  have hx : (fun _ => (1:ℝ)) ∈ LinearMap.ker (LinearMap.proj i : Space ι →ₗ[ℝ] ℝ) :=
    h.symm ▸ (Submodule.mem_top : _ ∈ (⊤ : Submodule ℝ _))
  exact one_ne_zero (show (1:ℝ) = 0 from hx)

lemma split_volume (ha : IsCompact A) (i : ι) (t : ℝ) :
    vol A = vol (lower A i t) + vol (upper A i t) := by
  have he : lower A i t ∪ upper A i t = A := by
    ext x
    simp only [lower,upper,mem_union,mem_inter_iff,mem_ofPred_eq,←and_or_left,le_total,and_true]
  have hd : AEDisjoint volume (lower A i t) (upper A i t) := by
    apply measure_mono_null _ (plane_null i t)
    exact fun _ h => le_antisymm h.1.2 h.2.2
  rw [←measureReal_union₀ (upper_compact ha i t).measurableSet.nullMeasurableSet hd
    (lower_compact ha i t).measure_ne_top (upper_compact ha i t).measure_ne_top,he]

lemma continuous_slice (ha : IsCompact A) (i : ι) :
    Continuous (fun t => vol (lower A i t)) := by
  let F (t : ℝ) := (lower A i t).indicator (1 : Space ι → ℝ)
  have he (t : ℝ) : vol (lower A i t) = ∫ x, F t x :=
    (integral_indicator_one (lower_compact ha i t).measurableSet).symm
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_of_dominated (bound:=A.indicator (1 : Space ι → ℝ))
  · exact Eventually.of_forall fun s =>
      (aestronglyMeasurable_const (b:=(1:ℝ))).indicator (lower_compact ha i s).measurableSet
  · apply Eventually.of_forall
    intro s
    apply ae_of_all
    intro x
    by_cases h : x ∈ A <;> simp [F,lower,indicator,h]
    split <;> norm_num
  · exact (integrableOn_const ha.measure_ne_top).integrable_indicator ha.measurableSet
  · have hn : ∀ᵐ x : Space ι ∂volume, x i ≠ t := by
      rw [ae_iff]
      simpa using plane_null i t
    filter_upwards [hn] with x hx
    apply ContinuousAt.congr (f:=fun _ => F t x) continuousAt_const
    rcases hx.lt_or_gt with h|h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [F,lower,indicator,h.le,le_of_lt (show x i < s from hs)]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [F,lower,h.not_ge,(show s < x i from hs).not_ge]

end
end BasisSampling.Geometry
