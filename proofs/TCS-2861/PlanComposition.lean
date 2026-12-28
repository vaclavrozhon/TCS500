import OneStep

/-! Running two decision trees on disjoint random coordinates.
The output of the first tree selects the second. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
variable {a b k l : ℕ} {β : Type}

def renameRow (e : Fin a → Fin n) (u : Row a) : Row n :=
  (Row.scalar u.bias).plus (Row.linear Finset.univ u.coef (fun j => Row.project (e j)))

lemma renameRow_val (e : Fin a → Fin n) (u : Row a) (x : Vec n) :
    (renameRow e u).val x = u.val (x ∘ e) := by
  simp only [renameRow,Row.val_plus,Row.val_scalar,Row.val_linear,Row.val_project]
  rfl

def expand (e : Fin a → Fin n) (f : α → Plan n β) : Plan a α → Plan n β
  | .leaf w => f w
  | .ask u t s => .ask (renameRow e u) (expand e f t) (expand e f s)

lemma depth_expand (e : Fin a → Fin n) (f : α → Plan n β)
    (hf : ∀ i, (f i).depth ≤ l) (t : Plan a α) :
    (expand e f t).depth ≤ t.depth + l := by
  induction t with
  | leaf w => simpa [expand,depth] using hf w
  | ask u t s ht hs =>
    rw [expand,depth,depth]
    omega

lemma answer_expand (e : Fin a → Fin n) (f : α → Plan n β) (t : Plan a α)
    (x : Vec n) :
    (expand e f t).answer x = (f (t.answer (x ∘ e))).answer x := by
  induction t with
  | leaf w => rfl
  | ask u t s ht hs =>
    rw [expand,answer,answer,renameRow_val,ht,hs]
    split <;> rfl

def chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β) :=
  expand (fun i => e (.inl i))
    (fun w => expand (fun j => e (.inr j)) .leaf (f w)) t

lemma depth_chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β)
    (ht : t.depth ≤ k) (hf : ∀ i, (f i).depth ≤ l) :
    (chain e t f).depth ≤ k+l := by
  apply le_trans _ (Nat.add_le_add_right ht l)
  apply depth_expand
  intro i
  exact le_trans (depth_expand _ _ (l:=0) (fun _ => le_rfl) _) (by simpa using hf i)

lemma answer_chain (e : Fin a ⊕ Fin b ≃ Fin n) (t : Plan a α) (f : α → Plan b β)
    (x : Vec n) :
    (chain e t f).answer x =
      (f (t.answer (Spacings.split e x).1)).answer (Spacings.split e x).2 := by
  rw [chain,answer_expand,answer_expand]
  rfl

end BasisSampling.Geometry.Exact.Binary.Plan
