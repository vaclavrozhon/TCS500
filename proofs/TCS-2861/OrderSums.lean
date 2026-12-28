import FiniteAggregate

/-! Aggregate order-indexed values in the larger time budget. The
body receives a position program for the order at the current address. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include h hx hs

lemma orderSum (a : ∀ i, (s i).Perm → ℕ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).Perm) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Natural (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Natural (fun i => (s i).oracle) L x (fun i => ∑ j, a i j) := by
  let f := fun i j => if ((s i).decoded j).isSome then a i ((s i).atIndex j) else 0
  have r : Natural (fun i => (s i).oracle) L x (fun i => ∑ j, f i j) := by
    refine (Natural.aggregate hx (h.numberOfSlots hx hs) f ?_).1
    intro κ p j w hw hi hc
    have e := (hi.seq (h.reindex p)).decodeIndex hw j hc
    have t := read p (fun i => (s (p i)).atIndex (j i)) hw hi e.contents
    exact e.success.pickNat hw t (Natural.const _ hw 0)
  exact r.congr (fun i => (s i).sumIndices (a i))

lemma orderProduct (a : ∀ i, (s i).Perm → ℕ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).Perm) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Natural (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Natural (fun i => (s i).oracle) L x (fun i => ∏ j, a i j) := by
  let f := fun i j => if ((s i).decoded j).isSome then a i ((s i).atIndex j) else 1
  have r : Natural (fun i => (s i).oracle) L x (fun i => ∏ j, f i j) := by
    refine (Natural.aggregate hx (h.numberOfSlots hx hs) f ?_).2
    intro κ p j w hw hi hc
    have e := (hi.seq (h.reindex p)).decodeIndex hw j hc
    have t := read p (fun i => (s (p i)).atIndex (j i)) hw hi e.contents
    exact e.success.pickNat hw t (Natural.const _ hw 1)
  exact r.congr (fun i => (s i).prodIndices (a i))

lemma orderRat (a : ∀ i, (s i).Perm → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).Perm) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction (fun i => (s i).oracle) L x (fun i => ∑ j, a i j) := by
  let f := fun i j => if ((s i).decoded j).isSome then a i ((s i).atIndex j) else 0
  have r : Fraction (fun i => (s i).oracle) L x (fun i => ∑ j, f i j) := by
    apply Fraction.sum hx (h.numberOfSlots hx hs) f
    intro κ p j w hw hi hc
    have e := (hi.seq (h.reindex p)).decodeIndex hw j hc
    have t := read p (fun i => (s (p i)).atIndex (j i)) hw hi e.contents
    exact e.success.pickRat hw t (Fraction.constant _ hw 0)
  exact r.congr (fun i => (s i).sumIndices (a i))

lemma address (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => (number (a i)).val) := by
  apply (h.numberOfSlots hx hs).locate hx (fun i => number (a i))
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have f := e.decodeIndex hw j hc
  have eq := Positions.same hw (e.dim hw) (fun i => (s (p i)).atIndex (j i))
    (fun i => a (p i)) f.contents (ha.pull p hi)
  apply (f.success.two eq hw (· && ·)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨he,hj⟩
    rw [←hj]
    exact ((s (p i)).indexFromOrder (j i) he).symm
  · intro he
    rw [he,Instance.decoded_number,Instance.atNumber]
    simp
end Computes
end
end BasisSampling.Program.Tape
