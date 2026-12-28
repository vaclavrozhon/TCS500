import RationalMoments

/-! Reindex the coordinate space without changing its volume.
The moment of the constant function one gives the desired result. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

lemma compact_pull {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [TopologicalSpace β] (e : α ≃ᵐ β)
    (h : Continuous e.symm) {A : Set β} (ha : IsCompact A) : IsCompact (e ⁻¹' A) := by
  have he : e ⁻¹' A = e.symm '' A := by
    ext x
    exact ⟨fun hx => ⟨_,hx,e.symm_apply_apply _⟩,by
      rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  rw [he]
  exact ha.image h

theorem volume_rational [Fintype ι] {A : Set (Space ι)} (hA : Region A) (hc : IsCompact A) :
    RatVal (vol A) := by
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e
  have hm : MeasurePreserving g.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) e).symm
  have he (y : Vec m) (i : ι) : g.symm y i = y (e i) := rfl
  have ho : Continuous g := by
    apply continuous_pi
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have eq (x : Space ι) : g x (e i) = x i := by rw [←he (g x) i,g.symm_apply_apply]
    simp_rw [eq]
    exact continuous_apply _
  have ht : Region (g.symm ⁻¹' A) := hA.preimage g.symm (fun i => Aff.proj (e i))
  have hk := compact_pull g.symm ho hc
  have hi := moments m _ ht hk (fun _ => 1) (.aff (.const RatVal.one))
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    hm.measure_preimage hc.measurableSet.nullMeasurableSet] at hi
  exact hi

variable [Fintype ι]
def pullPairs (A B : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)) ⁻¹' pairs A B c r

lemma pairs_rational {A B : Set (Space ι)} (ha : Region A) (hb : Region B)
    {c : Space ι} (hc : ∀ i, RatVal (c i)) {r : ℝ} (hr : RatVal r) :
    Region (pullPairs A B c r) := by
  let L : Space (ι ⊕ ι) → Space ι := fun z i => z (.inl i)
  let R : Space (ι ⊕ ι) → Space ι := fun z i => z (.inr i)
  have hl : ∀ i, Aff (fun z => L z i) := fun i => Aff.proj (ι:=ι ⊕ ι) (Sum.inl i)
  have hu : ∀ i, Aff (fun z => R z i) := fun i => Aff.proj (ι:=ι ⊕ ι) (Sum.inr i)
  let S := fun i => {z | 0 ≤ R z i - (L z i + c i - r)}
  let T := fun i => {z | 0 ≤ L z i + c i + r - R z i}
  have eq : pullPairs A B c r = ((L ⁻¹' A) ∩ (R ⁻¹' B)) ∩ ((⋂ i, S i) ∩ (⋂ i, T i)) := by
    ext z
    change (L z ∈ A ∧ R z ∈ B) ∧ ((∀ i, L z i + c i - r ≤ R z i) ∧
      (∀ i, R z i ≤ L z i + c i + r)) ↔ _
    simp [S,T,sub_nonneg]
  rw [eq]
  refine ((ha.preimage L hl).inter (hb.preimage R hu)).inter ((Region.all ?_).inter (Region.all ?_))
  · exact fun i => Region.half ((hu i).sub (((hl i).add (.const (hc i))).sub (.const hr)))
  · exact fun i => Region.half ((((hl i).add (.const (hc i))).add (.const hr)).sub (hu i))

theorem transfer_rational {A B : Set (Space ι)} (ha : Region A) (hb : Region B)
    (hA : IsCompact A) (hB : IsCompact B) {c : Space ι} (hc : ∀ i, RatVal (c i))
    {r : ℝ} (hr : RatVal r) : RatVal (transfer A B c r) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)
  have he : MeasurePreserving e volume (productVolume ι) :=
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℝ)).symm
  have ho : Continuous e.symm := by
    apply continuous_pi
    rintro (i|i)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd
  have hk := pairs_compact hA hB c r
  have h := volume_rational (pairs_rational ha hb hc hr) (compact_pull e ho hk)
  change RatVal (volume (e ⁻¹' pairs A B c r)).toReal at h
  rw [he.measure_preimage hk.measurableSet.nullMeasurableSet] at h
  exact h

end Exact
end
end BasisSampling.Geometry
