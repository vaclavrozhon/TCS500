import CubeSample

/-! Translating the displacement by the initial point turns the
independent sample into the volume integral used in the definition
of the transition probabilities. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {A B : Set (Space ι)} {r : ℝ} {c : Space ι}

omit [Fintype ι] in
lemma add_cube (x y c : Space ι) (r : ℝ) :
    x + y ∈ cube c r x ↔ y ∈ cube c r 0 := by
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> intro i <;>
    have h := hl i <;> have h' := hu i <;> dsimp at h h' ⊢ <;> linarith

def endpoint (z : Space ι × Space ι) := z.1 + z.2

lemma endpoint_volume (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    (productVolume ι) ((endpoint ⁻¹' B) ∩ (A ×ˢ cube c r 0)) =
    (productVolume ι) (pairs A B c r) := by
  have he : (endpoint ⁻¹' B) ∩ (A ×ˢ cube c r 0) =
      (fun z : Space ι × Space ι => (z.1,z.1+z.2)) ⁻¹' pairs A B c r := by
    ext z
    change z.1 + z.2 ∈ B ∧ z.1 ∈ A ∧ z.2 ∈ cube c r 0 ↔
      (z.1 ∈ A ∧ z.1 + z.2 ∈ B) ∧ z.1 + z.2 ∈ cube c r z.1
    rw [add_cube]
    tauto
  rw [he]
  exact (measurePreserving_prod_add volume volume).measure_preimage
    (pairs_compact ha hb c r).measurableSet.nullMeasurableSet

theorem endpoint_probability (ha : IsCompact A) (hb : IsCompact B)
    (c : Space ι) (hr : 0 < r) :
    ((uniform A).prod (uniform (cube c r 0))).real (endpoint ⁻¹' B) =
      transfer A B c r / (vol A * cubeVol ι r) := by
  have hm : Measurable (endpoint (ι:=ι)) := by unfold endpoint; fun_prop
  rw [measureReal_def,uniform,uniform,Measure.prod_smul_right,
    Measure.prod_smul_left,Measure.prod_restrict,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hb.measurableSet.preimage hm),endpoint_volume ha hb,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_inv,←measureReal_def,←measureReal_def,←measureReal_def,←vol,←vol,
    cube_size _ hr.le]
  rw [transfer,div_eq_mul_inv,mul_inv]
  ring

def destination (f g : Vec n → Space ι) (z : Vec n × Vec n) :=
  f z.1 + g z.2

theorem trial_probability (ha : IsCompact A) (hb : IsCompact B) (hr : 0 < r)
    {f g : Vec n → Space ι}
    (hf : MeasurePreserving f (volume.restrict (Binary.unit n)) (uniform A))
    (hg : MeasurePreserving g (volume.restrict (Binary.unit n)) (uniform (cube c r 0))) :
    ((volume.restrict (Binary.unit n)).prod (volume.restrict (Binary.unit n))).real
      (destination f g ⁻¹' B) = transfer A B c r / (vol A * cubeVol ι r) := by
  have hm : Measurable (endpoint (ι:=ι)) := by unfold endpoint; fun_prop
  rw [←endpoint_probability ha hb c hr]
  exact (hf.prod hg).measureReal_preimage (hb.measurableSet.preimage hm).nullMeasurableSet

end
end Spacings
end BasisSampling.Geometry.Exact
