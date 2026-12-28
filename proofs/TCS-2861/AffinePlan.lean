import GridBoxes

/-! A finite decision tree with rational affine comparisons.
Only one path need be followed on a given input. The union over
all possible tests is used solely to bound the number of grid
prefixes for which the answer may be delayed. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

inductive Plan (n : ℕ) (α : Type) where
  | leaf (a : α)
  | ask (u : Row n) (yes no : Plan n α)

namespace Plan
variable {α : Type}

def depth : Plan n α → ℕ
  | .leaf _ => 0
  | .ask _ t s => max t.depth s.depth + 1

def forms : Plan n α → RegionData n
  | .leaf _ => ∅
  | .ask u t s => insert u (t.forms ∪ s.forms)

noncomputable def answer : Plan n α → Vec n → α
  | .leaf a, _ => a
  | .ask u t s, x => if 0 ≤ u.val x then t.answer x else s.answer x

def probe : Plan n α → Grid n b → Option α
  | .leaf a, _ => some a
  | .ask u t s, i => match test u i with
    | none => none
    | some true => t.probe i
    | some false => s.probe i

lemma forms_count (t : Plan n α) : t.forms.card + 1 ≤ 2^t.depth := by
  induction t with
  | leaf a => simp [forms,depth]
  | ask u t s ht hs =>
    have h := Finset.card_insert_le u (t.forms ∪ s.forms)
    have hh := Finset.card_union_le t.forms s.forms
    have hu := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left t.depth s.depth))
    have hv := hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right t.depth s.depth))
    rw [forms,depth,pow_succ]
    omega

lemma probe_correct (hb : 0 < b) (t : Plan n α) (i : Grid n b) {a : α} (ha : t.probe i = some a)
    {x : Vec n} (hx : x ∈ box i) : t.answer x = a := by
  induction t with
  | leaf v => exact Option.some.inj ha
  | ask u t s ht hs =>
    rw [probe] at ha
    cases h : test u i with
    | none => simp [h] at ha
    | some v =>
      simp only [answer,←exact_test hb u i h hx]
      cases v
      · simp only [Bool.false_eq_true,if_false]
        exact hs (by simpa [h] using ha)
      · simp only [if_true]
        exact ht (by simpa [h] using ha)

lemma probe_none (t : Plan n α) (i : Grid n b) (ha : t.probe i = none) :
    i ∈ unresolved t.forms b := by
  rw [unresolved_iff]
  induction t with
  | leaf v => contradiction
  | ask u t s ht hs =>
    rw [probe] at ha
    rw [forms]
    cases h : test u i with
    | none => exact ⟨u,by simp,h⟩
    | some v =>
      cases v
      · obtain ⟨w,hw,he⟩ := hs (by simpa [h] using ha)
        exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_union_right _ hw),he⟩
      · obtain ⟨w,hw,he⟩ := ht (by simpa [h] using ha)
        exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_union_left _ hw),he⟩

lemma answer_measurable (t : Plan n α) (a : α) : MeasurableSet {x | t.answer x = a} := by
  induction t with
  | leaf z =>
    by_cases h : z = a <;> simp [answer,h]
  | ask u t s ht hs =>
    have hm : MeasurableSet {x | 0 ≤ u.val x} :=
      (isClosed_le continuous_const u.affine.cont).measurableSet
    have h : {x | (ask u t s).answer x = a} =
        ({x | 0 ≤ u.val x} ∩ {x | t.answer x = a}) ∪
        ({x | 0 ≤ u.val x}ᶜ ∩ {x | s.answer x = a}) := by
      ext x
      by_cases h : 0 ≤ u.val x <;> simp [answer,h]
    rw [h]
    exact (hm.inter ht).union (hm.compl.inter hs)

end Plan
end Binary
end BasisSampling.Geometry.Exact
