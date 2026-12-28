import AffinePlan

/-! The exact probability of a leaf is bracketed by the fraction
of grid prefixes that already force it and the same fraction with
all unresolved prefixes included. The brackets are valid at every
positive resolution. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
open scoped Classical

lemma unit_measurable (n : ℕ) : MeasurableSet (unit n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma unit_measure (n : ℕ) : volume (unit n) = 1 := by
  rw [unit,volume_pi_pi]
  simp [Real.volume_Ico]

lemma unit_finite {s : Set (Vec n)} (h : s ⊆ unit n) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [unit_measure]; exact ENNReal.one_ne_top) (measure_mono h)

def part (s : Finset (Grid n b)) := ⋃ i ∈ s, box i
lemma part_inside (hb : 0 < b) (s : Finset (Grid n b)) : part s ⊆ unit n :=
  Set.iUnion_subset fun i => Set.iUnion_subset fun _ => box_inside hb i
lemma part_mem {s : Finset (Grid n b)} {x : Vec n} :
    x ∈ part s ↔ ∃ i ∈ s, x ∈ box i := by simp [part]

namespace Plan
variable {α : Type}
def region (t : Plan n α) (a : α) := unit n ∩ {x | t.answer x = a}
def chance (t : Plan n α) (a : α) := vol (t.region a)
def hits (t : Plan n α) (a : α) (b : ℕ) :=
  Finset.univ.filter (fun i : Grid n b => t.probe i = some a)
def pending (t : Plan n α) (b : ℕ) :=
  Finset.univ.filter (fun i : Grid n b => t.probe i = none)

lemma hits_subset (hb : 0 < b) (t : Plan n α) (a : α) :
    part (t.hits a b) ⊆ t.region a := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := part_mem.mp hx
  exact ⟨box_inside hb i hx,t.probe_correct hb i (Finset.mem_filter.mp hi).2 hx⟩

lemma region_subset (hb : 0 < b) (t : Plan n α) (a : α) :
    t.region a ⊆ part (t.hits a b ∪ t.pending b) := by
  rintro x ⟨hx,he⟩
  rw [←grid_partition hb] at hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  refine part_mem.mpr ⟨i,?_,hi⟩
  cases h : t.probe i with
  | none => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  | some z =>
    have hz : z = a := (t.probe_correct hb i h hi).symm.trans he
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz ▸ h⟩)

theorem chance_bounds (hb : 0 < b) (t : Plan n α) (a : α) :
    ((t.hits a b).card:ℝ)/(b:ℝ)^n ≤ t.chance a ∧
    t.chance a ≤ ((t.hits a b).card+(t.pending b).card:ℝ)/(b:ℝ)^n := by
  have hh : t.region a ⊆ unit n := Set.inter_subset_left
  constructor
  · rw [←volume_union hb]
    exact measureReal_mono (hits_subset hb t a) (unit_finite hh)
  · refine (measureReal_mono (region_subset hb t a) (unit_finite (part_inside hb _))).trans ?_
    change vol (⋃ i ∈ (t.hits a b ∪ t.pending b), box i) ≤ _
    rw [volume_union hb]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)

theorem delay_count (t : Plan n α) (b : ℕ) :
    (t.pending b).card*b ≤ b^n * (2^t.depth * (2*n+1)) := by
  have he : t.pending b ⊆ unresolved t.forms b :=
    fun i hi => t.probe_none i (Finset.mem_filter.mp hi).2
  have hh := union_bound t.forms b
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  exact ((Nat.mul_le_mul_right _ (Finset.card_le_card he)).trans hh).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_succ_le t.forms_count)))

end Plan
end
end Binary
end BasisSampling.Geometry.Exact
