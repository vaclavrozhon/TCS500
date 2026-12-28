import RationalFibers

/-! The finite list of candidate heights suffices for all slices.
Add redundant rational bounds on the first coordinate, so both lists
are nonempty even for an empty polytope. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

lemma combine_constraints (L : Finset (Form (Fin (n+1)))) (h : ∀ f ∈ L, Aff f) :
    ∃ B T : Finset (Form (Fin n)), (∀ g ∈ B, Aff g) ∧ (∀ g ∈ T, Aff g) ∧
      ∀ y u, (∀ f ∈ L, 0 ≤ f (put u y)) → ∀ t,
        (∀ f ∈ L, 0 ≤ f (put t y)) ↔ Bounds B T y t := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [Bounds]⟩
  | @insert f L hn ih =>
    obtain ⟨B,T,hB,hT,he⟩ := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
    obtain ⟨B',T',hB',hT',he'⟩ := restrict_one (h f (by simp))
    refine ⟨B ∪ B',T ∪ T',fun g hg => (Finset.mem_union.mp hg).elim (hB g) (hB' g),
      fun g hg => (Finset.mem_union.mp hg).elim (hT g) (hT' g),?_⟩
    intro y u hu t
    rw [Finset.forall_mem_insert] at hu ⊢
    rw [he y u hu.2 t,he' y u hu.1 t]
    unfold Bounds
    simp only [Finset.mem_union]
    grind

structure Endpoints (P : Set (Vec (n+1))) (L R : Finset (Form (Fin n))) : Prop where
  left : L.Nonempty
  right : R.Nonempty
  affL : ∀ f ∈ L, Aff f
  affR : ∀ f ∈ R, Aff f
  describes : ∀ y, (slice P y).Nonempty → ∀ t, t ∈ slice P y ↔ Bounds L R y t

theorem endpoints {P : Set (Vec (n+1))} (hp : Region P) (hc : IsCompact P) :
    ∃ L R, Endpoints P L R := by
  obtain ⟨K,hK,hs⟩ := hp
  obtain ⟨B,T,hB,hT,he⟩ := combine_constraints K hK
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuous_apply (0 : Fin (n+1))).continuousOn
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let L : Form (Fin n) := fun _ => -(m:ℝ)
  let R : Form (Fin n) := fun _ => (m:ℝ)
  refine ⟨insert L B,insert R T,Finset.insert_nonempty _ _,Finset.insert_nonempty _ _,?_,?_,?_⟩
  · rw [Finset.forall_mem_insert]
    exact ⟨.const (RatVal.nat m).neg,hB⟩
  · rw [Finset.forall_mem_insert]
    exact ⟨.const (RatVal.nat m),hT⟩
  · rintro y ⟨u,hu⟩ t
    have hh : t ∈ slice P y ↔ Bounds B T y t :=
      (hs _).trans (he y u ((hs _).mp hu) t)
    simp only [Bounds,Finset.forall_mem_insert] at hh ⊢
    constructor
    · intro ht
      have h := (hC (put t y) ht).trans hm.le
      rw [Real.norm_eq_abs,put_zero] at h
      exact ⟨⟨(abs_le.mp h).1,(hh.mp ht).1⟩,⟨(abs_le.mp h).2,(hh.mp ht).2⟩⟩
    · exact fun h => hh.mpr ⟨h.1.2,h.2.2⟩

def DistinctAt (L : Finset (Form (Fin n))) (y : Vec n) :=
  ∀ f ∈ L, ∀ g ∈ L, f ≠ g → f y ≠ g y

lemma ae_distinct (L : Finset (Form (Fin n))) (h : ∀ f ∈ L, Aff f) :
    ∀ᵐ y ∂volume, DistinctAt L y := by
  unfold DistinctAt
  apply (ae_ball_iff L.countable_toSet).mpr
  intro f hf
  apply (ae_ball_iff L.countable_toSet).mpr
  intro g hg
  by_cases hn : f = g
  · exact ae_of_all _ fun _ he => (he hn).elim
  · filter_upwards [(h f hf).no_tie (h g hg) hn] with y hy
    exact fun _ => hy

end Exact
end
end BasisSampling.Geometry
