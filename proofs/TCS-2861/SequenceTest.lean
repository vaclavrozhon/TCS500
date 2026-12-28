import RenamedTest

/-! One path through a composite plan. Restrict a digit vector to
the correct block of coordinates, evaluate the first stage, then pass
the resulting state to the next evaluator. Failure propagates. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {a b k n : ℕ} {α β : Type}

lemma expand_probe {e : Fin a → Fin n} (he : Function.Injective e)
    (f : α → Plan n β) (t : Plan a α) (x : Grid n b) :
    (expand e f t).probe x = (t.probe (x ∘ e)).bind fun y => (f y).probe x := by
  induction t with
  | leaf w => rfl
  | ask u t s ht hs =>
    rw [expand,probe,probe,renamed_test he,ht,hs]
    cases test u (x ∘ e) with
    | none => rfl
    | some a => cases a <;> rfl

lemma chain_probe (e : Fin a ⊕ Fin k ≃ Fin n) (t : Plan a α) (f : α → Plan k β)
    (x : Grid n b) :
    (chain e t f).probe x = (t.probe (fun i => x (e (.inl i)))).bind
      fun y => (f y).probe (fun i => x (e (.inr i))) := by
  have hl : Function.Injective (fun i : Fin a => e (.inl i)) :=
    e.injective.comp Sum.inl_injective
  have hr : Function.Injective (fun i : Fin k => e (.inr i)) :=
    e.injective.comp Sum.inr_injective
  rw [chain,expand_probe hl]
  congr 1
  funext y
  rw [expand_probe hr]
  change ((f y).probe (fun i => x (e (.inr i)))).bind some = _
  cases (f y).probe (fun i => x (e (.inr i))) <;> rfl

lemma raise_probe (t : Plan n α) (x : Grid (n+1) b) :
    t.raise.probe x = t.probe (x ∘ Fin.succ) := by
  induction t with
  | leaf w => rfl
  | ask u t s ht hs => rw [raise,probe,probe,lift_test,ht,hs]

def half (x : Grid (n+1) b) :=
  test ((Row.project 0).minus (Row.scalar (1/2))) x

lemma blend_probe (t s : Plan n α) (x : Grid (n+1) b) :
    (blend t s).probe x = (half x).bind fun h =>
      (if h then t else s).probe (x ∘ Fin.succ) := by
  rw [blend,probe,half,raise_probe,raise_probe]
  cases test ((Row.project 0).minus (Row.scalar (1/2))) x with
  | none => rfl
  | some h => cases h <;> rfl

def successive (g : α → Grid n b → Option α) (i : α) :
    (l : ℕ) → Grid (n*l) b → Option α
  | 0, _ => some i
  | l+1, x =>
    let e := finSumFinEquiv.trans (finCongr (Nat.mul_succ n l).symm)
    (successive g i l (fun j => x (e (.inl j)))).bind fun y => g y (fun j => x (e (.inr j)))

theorem repeat_probe (f : α → Plan n α) (g : α → Grid n b → Option α)
    (hg : ∀ i x, (f i).probe x = g i x) (i : α) (l : ℕ) (x : Grid (n*l) b) :
    (repeatPlan f i l).probe x = successive g i l x := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [repeatPlan,chain_probe,ih,hg,successive]

end BasisSampling.Geometry.Exact.Binary.Plan
