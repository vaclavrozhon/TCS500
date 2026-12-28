import SortVolume

/-! The spacings of independent uniform coordinates have the
normalized volume law on the simplex. The statement includes the
zero dimensional case, with its single empty vector. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

lemma closed_volume (n : ℕ) : volume (closed n) = 1 := by
  rw [closed,←Set.pi_univ_Icc,volume_pi_pi]
  simp [Real.volume_Icc]

lemma ae_closed (n : ℕ) : Binary.unit n =ᵐ[volume] closed n := by
  apply ae_eq_of_subset_of_measure_ge _ _ (Binary.unit_measurable n).nullMeasurableSet
  · rw [closed_volume]
    exact ENNReal.one_ne_top
  · exact fun _ h => ⟨fun i => (h i trivial).1,fun i => (h i trivial).2.le⟩
  · rw [Binary.unit_measure,closed_volume]

def sample (x : Vec n) := gaps (arrange x)

lemma gaps_measurable : Measurable (gaps (n:=n)) :=
  (Matrix.toLin' (initialSums n)⁻¹).continuous_of_finiteDimensional.measurable

lemma sample_measurable : Measurable (sample (n:=n)) :=
  gaps_measurable.comp arrange_measurable

lemma pull_gaps (s : Set (Vec n)) : ordered n ∩ (gaps ⁻¹' s) =
    (initialSums n).mulVec '' (standard n ∩ s) := by
  ext x
  constructor
  · intro hx
    refine ⟨gaps x,⟨?_,hx.2⟩,recover x⟩
    rw [←initialSums_iff,recover]
    exact hx.1
  · rintro ⟨y,⟨hy,hs⟩,rfl⟩
    exact ⟨initialSums_map y hy,show gaps _ ∈ s by rwa [recover']⟩

lemma push_sums (s : Set (Vec n)) :
    volume ((initialSums n).mulVec '' s) = volume s := by
  have he := Measure.addHaar_image_linearMap volume (Matrix.toLin' (initialSums n)) s
  rw [LinearMap.det_toLin',det_initialSums,abs_one,ENNReal.ofReal_one,one_mul] at he
  exact he

theorem sample_volume {s : Set (Vec n)} (hs : MeasurableSet s) :
    volume (Binary.unit n ∩ (sample ⁻¹' s)) =
      (Fintype.card (Equiv.Perm (Fin n)):ENNReal) * volume (standard n ∩ s) := by
  calc
    _ = volume (closed n ∩ (arrange ⁻¹' (gaps ⁻¹' s))) := by
      apply measure_congr
      filter_upwards [ae_closed n] with x hx
      exact propext (and_congr (iff_of_eq hx) Iff.rfl)
    _ = _ := by rw [sorted_volume (hs.preimage gaps_measurable),pull_gaps,push_sums]

theorem normalization (n : ℕ) :
    (Fintype.card (Equiv.Perm (Fin n)):ENNReal) = (volume (standard n))⁻¹ := by
  apply ENNReal.eq_inv_of_mul_eq_one_left
  simpa only [Set.preimage_univ,Set.inter_univ,Binary.unit_measure] using
    (sample_volume (n:=n) MeasurableSet.univ).symm

def uniform {X : Type} [MeasureSpace X] (s : Set X) : Measure X :=
  (volume s)⁻¹ • volume.restrict s

lemma uniform_apply {X : Type} [MeasureSpace X] {t : Set X} (s : Set X)
    (ht : MeasurableSet t) : uniform s t = (volume s)⁻¹ * volume (s ∩ t) := by
  rw [uniform,Measure.smul_apply,Measure.restrict_apply ht,Set.inter_comm,smul_eq_mul]

theorem sample_uniform (n : ℕ) :
    MeasurePreserving sample (volume.restrict (Binary.unit n)) (uniform (standard n)) := by
  refine ⟨sample_measurable,?_⟩
  ext s hs
  rw [Measure.map_apply sample_measurable hs,Measure.restrict_apply (hs.preimage sample_measurable),
    Set.inter_comm,sample_volume hs,normalization,uniform_apply _ hs]

end
end Spacings
end BasisSampling.Geometry.Exact
