import ProposalPlan

/-! The two signs of the displacement each have a bounded depth
decision tree. Each such tree accounts for all outcomes, including
rejection, and has the directed transition volumes off the diagonal. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Atlas500.GroupC
variable {n : ℕ} {α : Type}

lemma chance_measure (t : Plan n α) (a : α) :
    t.chance a = (Spacings.draws n).real {x | t.answer x = a} := by
  rw [chance,region,vol,measureReal_def,measureReal_def,Spacings.draws,
    Measure.restrict_apply (t.answer_measurable a),Set.inter_comm]

theorem chance_law [Fintype α] (t : Plan n α) : law t.chance := by
  refine ⟨fun _ => measureReal_nonneg,?_⟩
  have hh : ⋃ a, t.region a = unit n := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,hx⟩ => hx.1,fun hx => ⟨t.answer x,hx,rfl⟩⟩
  have hd : Pairwise (Function.onFun Disjoint t.region) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have he := measureReal_iUnion_fintype (μ:=volume) hd
    (fun a => (unit_measurable n).inter (t.answer_measurable a))
    (fun a => unit_finite (s:=t.region a) Set.inter_subset_left)
  rw [hh,measureReal_def,unit_measure,ENNReal.toReal_one] at he
  exact he.symm

end BasisSampling.Geometry.Exact.Binary.Plan

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary
variable {m : ℕ}

theorem directed (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ i : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    {b : Vector I p r} {r₀ : ℝ} (hb : ∀ j, RatVal (b j)) (hq : RatVal r₀) (hr₀ : 0 < r₀) :
    ∃ t : Plan m (Admissible I p r), t.depth ≤ comparisonsNeeded n d ∧
      ∀ j, i ≠ j → t.chance j =
        transfer (tiles τ (frame τ c) i) (tiles τ (frame τ c) j) b r₀ /
          (vol (tiles τ (frame τ c) i)*cubeVol (Axis I p r) r₀) := by
  obtain ⟨t,ht,hu⟩ := proposal_plan hm hp τ i c e a hb hq
  have hk := (tiling hm hp hr τ hn).toTiles
  have h : Spacings.KernelTrial (tiles τ (frame τ c)) i b r₀ (proposal τ i c e a b r₀) :=
    fun _ hB => Spacings.single_trial (hk.compact i) hB hr₀
      (place_uniform hm hp hr τ i hn e) (Spacings.move_uniform e b hr₀) a
  refine ⟨t,ht,fun j hij => ?_⟩
  rw [Plan.chance_measure]
  exact Spacings.label_probability hk h (fun x => hu x trivial) hij

end Polar
end
end BasisSampling.Program
