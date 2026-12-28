import PlanComposition

/-! Independence of the two groups of coordinates yields the
usual rule for composing finite transition probabilities. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
variable {a b : ℕ} {β : Type} [Fintype α]

theorem chance_chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β)
    (w : β) :
    (chain e t f).chance w = ∑ i, t.chance i * (f i).chance w := by
  let S (i : α) := t.region i ×ˢ (f i).region w
  have hh : (chain e t f).region w = Spacings.split e ⁻¹' (⋃ i, S i) := by
    ext x
    have hu : x ∈ unit n ↔ (Spacings.split e x).1 ∈ unit a ∧
        (Spacings.split e x).2 ∈ unit b := by rw [←Spacings.unit_split e]; rfl
    simp only [S,region,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,
      hu,answer_chain]
    constructor
    · exact fun h => ⟨_,⟨h.1.1,rfl⟩,h.1.2,h.2⟩
    · rintro ⟨i,⟨hx,rfl⟩,hy,hz⟩
      exact ⟨⟨hx,hy⟩,hz⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.1.2.symm.trans hj.1.2)
  have hm (i : α) : MeasurableSet (S i) :=
    (t.region_measurable i).prod ((f i).region_measurable w)
  have hv (i : α) : (volume.prod volume) (S i) ≠ ⊤ := by
    unfold S
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (unit_finite Set.inter_subset_left) (unit_finite Set.inter_subset_left)
  rw [chance,vol,hh,(Spacings.full_split e).measureReal_preimage
    (MeasurableSet.iUnion hm).nullMeasurableSet,measureReal_iUnion_fintype hd hm hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chance,vol,measureReal_def,S,Measure.prod_prod,ENNReal.toReal_mul]

end BasisSampling.Geometry.Exact.Binary.Plan
