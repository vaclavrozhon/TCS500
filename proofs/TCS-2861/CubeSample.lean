import TileSample

/-! A fresh block of coordinates supplies a uniform displacement.
We use the same affine transformation for either choice of sign
of the center. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]

def shift (c : Space ι) (r : ℝ) (u : Space ι) : Space ι :=
  fun i => 2*r*u i + (c i - r)

omit [Fintype ι] in
lemma shift_image (c : Space ι) {r : ℝ} (hr : 0 < r) :
    shift c r '' Set.Icc (0 : Space ι) 1 = cube c r 0 := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    constructor <;> intro i <;> simp only [shift,Pi.zero_apply]
    · have h : 0 ≤ u i := hu.1 i
      nlinarith
    · have h : u i ≤ 1 := hu.2 i
      nlinarith
  · intro hx
    refine ⟨fun i => (x i - (c i - r))/(2*r),⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · have h : 0 + c i - r ≤ x i := hx.1 i
      exact div_nonneg (by linarith) (by positivity)
    · have h : x i ≤ 0 + c i + r := hx.2 i
      exact (div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by simp only [Pi.one_apply]; linarith)
    · ext i
      simp only [shift]
      field_simp
      ring

lemma shift_volume (c : Space ι) {r : ℝ} (hr : 0 < r) (s : Set (Space ι)) :
    volume (shift c r '' s) =
      ENNReal.ofReal ((2*r)^Module.finrank ℝ (Space ι)) * volume s := by
  let t : Space ι := fun i => c i - r
  have he : shift c r '' s =
      (fun x : Space ι => x + (-t)) ⁻¹' shrink (2*r) s := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,(add_neg_cancel_right ((2*r) • u) t).symm⟩
    · rintro ⟨u,hu,h⟩
      change (2*r) • u = x + (-t) at h
      exact ⟨u,hu,show (2*r) • u + t = x by rw [h,neg_add_cancel_right]⟩
  rw [he,measure_preimage_add_right]
  exact Measure.addHaar_smul_of_nonneg volume (by positivity) s

def move (e : ι ≃ Fin n) (c : Space ι) (r : ℝ) (u : Vec n) :=
  shift c r (u ∘ e)

lemma lift_cube (e : ι ≃ Fin n) :
    MeasurePreserving (fun u : Vec n => u ∘ e)
      (volume.restrict (Binary.unit n)) (uniform (Set.Icc (0 : Space ι) 1)) := by
  have he : (fun u : Vec n => u ∘ e) ⁻¹' Set.Icc (0 : Space ι) 1 = closed n := by
    ext x
    exact and_congr (e.surjective.forall (p:=fun j => 0 ≤ x j)).symm
      (e.surjective.forall (p:=fun j => x j ≤ 1)).symm
  have h := renumber_uniform (A:=Set.Icc (0 : Space ι) 1) e measurableSet_Icc
  have hm : uniform (closed n) = volume.restrict (Binary.unit n) := by
    rw [uniform,closed_volume,inv_one,one_smul,Measure.restrict_congr_set (ae_closed n)]
  rw [he,hm] at h
  exact h

theorem move_uniform (e : ι ≃ Fin n) (c : Space ι) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (move e c r) (volume.restrict (Binary.unit n)) (uniform (cube c r 0)) := by
  rw [←shift_image c hr]
  have h : Continuous (shift c r) := by unfold shift; fun_prop
  exact (uniform_image h.measurable (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top (shift_volume c hr) _).comp (lift_cube e)

end
end Spacings
end BasisSampling.Geometry.Exact
