import SpacingLaw

/-! Transporting normalized volume through a change of coordinates.
The constant factor from the determinant cancels, even when the
unscaled region has very small volume. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

lemma uniform_preimage {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    {f : X → Y} (h : MeasurePreserving f volume volume) {A : Set Y}
    (ha : MeasurableSet A) :
    MeasurePreserving f (uniform (f ⁻¹' A)) (uniform A) := by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,uniform_apply _ (hs.preimage h.measurable),
    uniform_apply _ hs,←Set.preimage_inter,h.measure_preimage ha.nullMeasurableSet,
    h.measure_preimage (ha.inter hs).nullMeasurableSet]

lemma uniform_image {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    {f : X → Y} (h : Measurable f) {c : ENNReal}
    (hz : c ≠ 0) (ht : c ≠ ⊤)
    (hv : ∀ s : Set X, volume (f '' s) = c * volume s) (A : Set X) :
    MeasurePreserving f (uniform A) (uniform (f '' A)) := by
  refine ⟨h,?_⟩
  ext s hs
  rw [Measure.map_apply h hs,uniform_apply _ (hs.preimage h),uniform_apply _ hs,
    ←Set.image_inter_preimage,hv,hv,ENNReal.mul_inv (.inl hz) (.inl ht)]
  calc
    _ = (c⁻¹*c) * ((volume A)⁻¹ * volume (A ∩ f ⁻¹' s)) := by
      rw [ENNReal.inv_mul_cancel hz ht,one_mul]
    _ = _ := by ac_rfl

variable {ι : Type} [Fintype ι]

lemma matrix_uniform [DecidableEq ι] (M : Matrix ι ι ℝ) (hm : M.det ≠ 0)
    (A : Set (Space ι)) : MeasurePreserving M.mulVec (uniform A) (uniform (M.mulVec '' A)) := by
  refine uniform_image (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hm)).ne' ENNReal.ofReal_ne_top ?_ A
  intro s
  rw [←LinearMap.det_toLin']
  exact Measure.addHaar_image_linearMap volume (Matrix.toLin' M) s

lemma renumber_uniform (e : ι ≃ Fin n) {A : Set (Space ι)} (ha : MeasurableSet A) :
    MeasurePreserving (fun x : Vec n => x ∘ e)
      (uniform ((fun x : Vec n => x ∘ e) ⁻¹' A)) (uniform A) :=
  uniform_preimage (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm ha

end
end Spacings
end BasisSampling.Geometry.Exact
