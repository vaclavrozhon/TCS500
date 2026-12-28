import BoundaryRule

/-! A group of rational comparisons followed by a continuation
chosen from their answers. The depth counts only comparisons on
the actual path through the tree. -/
namespace BasisSampling.Geometry.Exact
open Compute
variable {n : ℕ}

lemma Aff.represent {f : Form (Fin n)} (hf : Aff f) : ∃ u : Row n, ∀ x, u.val x = f x := by
  induction hf with
  | const h =>
    obtain ⟨q,rfl⟩ := h
    exact ⟨Row.scalar q,Row.val_scalar _⟩
  | proj i => exact ⟨Row.project i,Row.val_project _⟩
  | add _ _ h g =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := g
    exact ⟨u.plus v,fun x => by rw [Row.val_plus,hu,hv]⟩
  | mul h _ g =>
    obtain ⟨q,rfl⟩ := h
    obtain ⟨u,hu⟩ := g
    exact ⟨u.times q,fun x => by rw [Row.val_times,hu]⟩

namespace Binary.Plan
variable {α ι : Type} {k : ℕ}

def Solves (k : ℕ) (s : Set (Vec n)) (Q : Vec n → α → Prop) : Prop :=
  ∃ t : Plan n α, t.depth ≤ k ∧ ∀ x ∈ s, Q x (t.answer x)

lemma split_test {f : Form (Fin n)} (hf : Aff f) {s : Set (Vec n)} {Q : Vec n → α → Prop}
    (hy : Solves k {x | x ∈ s ∧ 0 ≤ f x} Q)
    (hn : Solves k {x | x ∈ s ∧ ¬0 ≤ f x} Q) : Solves (k+1) s Q := by
  obtain ⟨a,da,ha⟩ := hy
  obtain ⟨b,db,hb⟩ := hn
  obtain ⟨u,hu⟩ := hf.represent
  refine ⟨.ask u a b,Nat.add_le_add_right (max_le da db) _,fun x hx => ?_⟩
  rw [answer,hu]
  split
  · exact ha _ ⟨hx,by assumption⟩
  · exact hb _ ⟨hx,by assumption⟩

def Fixed (S : Finset ι) (v : ι → Form (Fin n)) (s : Set (Vec n)) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ S, 0 ≤ v i x ↔ 0 ≤ v i y

lemma ask_all (S : Finset ι) (v : ι → Form (Fin n)) (hv : ∀ i, Aff (v i))
    {s : Set (Vec n)} {Q : Vec n → α → Prop}
    (h : ∀ s' ⊆ s, Fixed S v s' → Solves k s' Q) : Solves (k+S.card) s Q := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => simpa using h s Set.Subset.rfl (fun _ _ _ _ _ hi => by simp at hi)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,←add_assoc]
    apply split_test (hv i)
    · apply ih
      intro t ht hh
      apply h t (fun x hx => (ht hx).1)
      intro x hx y hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact iff_of_true (ht hx).2 (ht hy).2
      · exact hh _ hx _ hy j hj
    · apply ih
      intro t ht hh
      apply h t (fun x hx => (ht hx).1)
      intro x hx y hy j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact iff_of_false (ht hx).2 (ht hy).2
      · exact hh _ hx _ hy j hj

lemma comparisons [Fintype ι] (v : ι → Form (Fin n)) (hv : ∀ i, Aff (v i))
    {Q : Vec n → α → Prop} (fallback : α)
    (h : ∀ x : Vec n, Solves k {y | ∀ i j, v i x ≤ v j x ↔ v i y ≤ v j y} Q) :
    Solves (k+Fintype.card ι*Fintype.card ι) Set.univ Q := by
  let w (a : ι × ι) := fun x => v a.2 x - v a.1 x
  rw [←Fintype.card_prod,←Finset.card_univ]
  apply ask_all _ w (fun a => (hv _).sub (hv _))
  intro s _ hs
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · exact ⟨.leaf fallback,Nat.zero_le _,by simp [he]⟩
  obtain ⟨t,ht,hu⟩ := h x
  refine ⟨t,ht,fun y hy => hu _ ?_⟩
  intro i j
  simpa only [w,sub_nonneg] using hs x hx y hy (i,j) (Finset.mem_univ _)

end Binary.Plan
end BasisSampling.Geometry.Exact
