import EnumerateProgram

/-! Sums and products indexed by the admissible orders. A failed
address contributes the neutral element. Every admissible order
occurs exactly once among the successful addresses. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Natural.aggregate (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i) → ℕ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Natural O L x (fun i => ∑ j, a i j) ∧ Natural O L x (fun i => ∏ j, a i j) := by
  have t : Table O L x (fun i j => intWord (a i j)) := by
    apply Table.make hx hn
    intro κ p j w hw hi hc
    exact ((read p j hw hi hc).cast hw).word hw
  constructor
  · apply ((t.sumInt hx hn).pos hx).congr
    intro i; rw [←Nat.cast_sum,Int.toNat_natCast]
  · apply ((t.prodInt hx hn).pos hx).congr
    intro i; rw [←Nat.cast_prod,Int.toNat_natCast]

namespace Instance
variable (s : Instance)

def atIndex (j : s.Index) := (s.decoded j).getD s.base

lemma atNumber (a : s.Perm) : s.atIndex (number a) = a := by
  rw [atIndex,s.decoded_number]; rfl

lemma indexFromOrder (j : s.Index) (h : (s.decoded j).isSome) : number (s.atIndex j) = j := by
  apply s.number_decoded j
  unfold atIndex
  cases e : s.decoded j with
  | none => simp [e] at h
  | some a => rfl

@[to_additive]
lemma prodIndices {α : Type} [CommMonoid α] (a : s.Perm → α) :
    (∏ j : s.Index, if (s.decoded j).isSome then a (s.atIndex j) else 1) = ∏ j, a j := by
  rw [←prod_filter]
  apply prod_bij (fun j _ => s.atIndex j)
  · intro j hj; exact mem_univ _
  · intro j hj k hk he
    calc
      j = number (s.atIndex j) := (s.indexFromOrder j (mem_filter.mp hj).2).symm
      _ = number (s.atIndex k) := congrArg number he
      _ = k := s.indexFromOrder k (mem_filter.mp hk).2
  · intro j _
    exact ⟨number j,by simp [s.decoded_number],s.atNumber j⟩
  · intro j _; rfl
end Instance
end
end BasisSampling.Program.Tape
