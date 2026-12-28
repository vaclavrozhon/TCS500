import GridRefine

/-! Continuation values conditional on a given prefix. They split
exactly under the next group of independent bits and reduce to the
terminal value as soon as the affine tests give an answer. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open scoped Classical
variable {α : Type} [Fintype α]

def cellMass (t : Plan n α) (a : α) (i : Grid n b) := vol (box i ∩ t.region a)
def payoff (t : Plan n α) (g : α → ℝ) (i : Grid n b) :=
  (b:ℝ)^n * ∑ a, t.cellMass a i * g a

omit [Fintype α] in
lemma mass_split (hb : 0 < b) (t : Plan n α) (a : α) (i : Grid n b) :
    t.cellMass a i = ∑ r : Grid n 2, t.cellMass a (child i r) := by
  let A (r : Grid n 2) := box (child i r) ∩ t.region a
  have hh : box i ∩ t.region a = ⋃ r, A r := by
    rw [←child_union hb i,Set.iUnion_inter]
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro r s h
    exact (children_disjoint i h).mono Set.inter_subset_left Set.inter_subset_left
  have hm (r) : MeasurableSet (A r) :=
    (box_measurable (show 0 < b*2 by omega) _).inter
      ((unit_measurable n).inter (t.answer_measurable a))
  have hs (r) : volume (A r) ≠ ⊤ :=
    unit_finite (Set.inter_subset_left.trans (box_inside (show 0 < b*2 by omega) _))
  rw [cellMass,hh]
  exact measureReal_iUnion_fintype hdis hm hs

lemma payoff_nn (t : Plan n α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) (i : Grid n b) :
    0 ≤ t.payoff g i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => mul_nonneg measureReal_nonneg (hg a))

lemma payoff_split (hb : 0 < b) (t : Plan n α) (g : α → ℝ) (i : Grid n b) :
    t.payoff g i = nextMean (fun j => t.payoff g j) i := by
  have he : (∑ a, t.cellMass a i * g a) =
      ∑ r : Grid n 2, ∑ a, t.cellMass a (child i r) * g a := by
    rw [Finset.sum_comm (s := Finset.univ (α := Grid n 2))]
    apply Finset.sum_congr rfl
    intro a _
    rw [mass_split hb t a i,Finset.sum_mul]
  simp only [payoff,nextMean,mean,←Finset.mul_sum,he,Nat.cast_mul,mul_pow]
  field_simp

lemma payoff_done (hb : 0 < b) (t : Plan n α) (g : α → ℝ) (i : Grid n b) (a : α)
    (ha : t.probe i = some a) : t.payoff g i = g a := by
  have hf : box i ⊆ t.region a :=
    fun x hx => ⟨box_inside hb i hx,t.probe_correct hb i ha hx⟩
  have hh (z : α) (hz : z ≠ a) : box i ∩ t.region z = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact hz (Eq.trans (show t.answer x = z from hx.2.2).symm (t.probe_correct hb i ha hx.1))
  rw [payoff,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [cellMass,Set.inter_eq_left.mpr hf,box_volume hb]
    field_simp
  · intro z _ hz
    simp [cellMass,hh z hz,vol]

def start (n : ℕ) : Grid n 1 := fun _ => 0
lemma start_eq (n : ℕ) : box (start n) = unit n := by
  rw [box_eq (by decide)]
  simp [unit,start]

lemma payoff_start (t : Plan n α) (g : α → ℝ) :
    t.payoff g (start n) = ∑ a, t.chance a * g a := by
  simp [payoff,cellMass,start_eq,chance,region,←Set.inter_assoc]

end Plan
end
end Binary
end BasisSampling.Geometry.Exact
