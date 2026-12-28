import Quiet
import Mathlib.MeasureTheory.Integral.Prod

/-! Proposal flow as the product measure of a set of ordered pairs.
The reverse move changes the sign of the fixed displacement. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

abbrev productVolume (ι : Type) [Fintype ι] : Measure (Space ι × Space ι) :=
  volume.prod volume

def pairs (A B : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  (A ×ˢ B) ∩ {z | z.2 ∈ cube c r z.1}

def transfer (A B : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  (productVolume ι).real (pairs A B c r)

variable {r : ℝ} {c : Space ι}

omit [Fintype ι] in
lemma pairs_compact (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    IsCompact (pairs A B c r) := by
  apply (ha.prod hb).inter_right
  have he : {z : Space ι × Space ι | z.2 ∈ cube c r z.1} =
      {z | ∀ i, z.1 i + c i - r ≤ z.2 i ∧ z.2 i ≤ z.1 i + c i + r} := by
    ext z
    exact (forall_and).symm
  rw [he,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_and]
  have hx : Continuous (fun z : Space ι × Space ι => z.1 i) := by fun_prop
  have hy : Continuous (fun z : Space ι × Space ι => z.2 i) := by fun_prop
  exact (isClosed_le ((hx.add continuous_const).sub continuous_const) hy).inter
    (isClosed_le hy ((hx.add continuous_const).add continuous_const))

omit [Fintype ι] in
lemma flip_cube (x y : Space ι) (c : Space ι) (r : ℝ) :
    y ∈ cube c r x ↔ x ∈ cube (-c) r y := by
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> intro i <;>
    have h := hl i <;> have h' := hu i <;> dsimp at h h' ⊢ <;> linarith

theorem transfer_reverse (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    transfer A B c r = transfer B A (-c) r := by
  have he : pairs A B c r = Prod.swap ⁻¹' pairs B A (-c) r := by
    ext z
    change (z.1 ∈ A ∧ z.2 ∈ B) ∧ z.2 ∈ cube c r z.1 ↔
      (z.2 ∈ B ∧ z.1 ∈ A) ∧ z.1 ∈ cube (-c) r z.2
    rw [flip_cube]
    tauto
  simp only [transfer,measureReal_def,productVolume,he,
    ←Measure.map_apply measurable_swap (pairs_compact hb ha (-c) r).measurableSet,
    Measure.prod_swap]

lemma pair_integral (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (r : ℝ) :
    productVolume ι (pairs A B c r) =
      ∫⁻ x, A.indicator (fun x => volume (cube c r x ∩ B)) x := by
  rw [productVolume,Measure.prod_apply (pairs_compact ha hb c r).measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [pairs,hx,and_comm]
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' pairs A B c r = ∅ := by
      ext y
      simp [pairs,hx]
    rw [he,measure_empty]

theorem transfer_upper (ha : IsCompact A) (hb : IsCompact B) (c : Space ι) (hr : 0 ≤ r) :
    transfer A B c r ≤ vol A * cubeVol ι r := by
  let Q := cube c r (0 : Space ι)
  have he (x : Space ι) : volume (cube c r x) = volume Q := by
    apply (ENNReal.toReal_eq_toReal_iff' (cube_compact _ _ _).measure_ne_top
      (cube_compact _ _ _).measure_ne_top).mp
    exact (cube_size c hr x).trans (cube_size c hr 0).symm
  have hl : productVolume ι (pairs A B c r) ≤ volume Q * volume A := by
    rw [pair_integral ha hb,←setLIntegral_const,←lintegral_indicator ha.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      exact (measure_mono inter_subset_left).trans_eq (he x)
    · simp [hx]
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (cube_compact _ _ _).measure_ne_top
    ha.measure_ne_top) hl
  rw [ENNReal.toReal_mul,mul_comm] at hm
  rw [←cube_size c hr 0]
  exact hm

end
end BasisSampling.Geometry
