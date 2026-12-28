import IndexValidation

/-! Generating the admissible order at a given address, and checking
two admissible orders for equality. The index ranges over all
functions on the ground set, with unused addresses flagged. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Positions.same (hx : Sized L x) (hn : Unary O L x (fun i => (s i).n))
    (σ τ : ∀ i, (s i).Perm)
    (h : Positions O L x (fun i => (σ i).val)) (k : Positions O L x (fun i => (τ i).val)) :
    Gate O L x (fun i => decide (σ i = τ i)) := by
  refine Gate.cong (Gate.allFin hx hn
    (fun i j => ((σ i).val j).val = ((τ i).val j).val) ?_) ?_
  · intro κ p j w hw hi hc
    apply ((h p j hw hi hc).equal (k p j hw hi hc) hw).cong
    intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun he => Subtype.ext (Equiv.ext (fun j => Fin.ext (he j))),fun he j => by rw [he]⟩

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, (s i).Index) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
include h hx hj

lemma arrangement :
    Positions (fun i => (s i).oracle) L x (fun i => ((s i).arranged (j i)).val) := by
  apply h.byBlocks hx (fun i => finFunctionFinEquiv.symm (j i))
  intro κ p a b w hw hi ha hb
  have n := (hi.seq (h.reindex p)).dim hw
  have u := ((hj.reindex p).after hi).binary hw
  have x := n.unpackDigit (j:=a) (k:=fun i => j (p i)) hw ha u
  have y := n.unpackDigit (j:=b) (k:=fun i => j (p i)) hw hb u
  exact x.lt y hw

theorem decodeIndex :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i => (s i).decoded (j i)) := by
  let a := fun i => (s i).arranged (j i)
  let P := fun i k => ((a i).val k).val = (finFunctionFinEquiv.symm (j i) k).val
  have g : Gate (fun i => (s i).oracle) L x (fun i => decide (∀ k, P i k)) := by
    refine Gate.cong (Gate.allFin hx (h.dim hx) P ?_) (by intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq])
    intro κ p k w hw hi hc
    have n := (hi.seq (h.reindex p)).dim hw
    have u := ((hj.reindex p).after hi).binary hw
    apply ((h.arrangement hx j hj p k hw hi hc).equal
      (n.unpackDigit (j:=k) (k:=fun i => j (p i)) hw hc u) hw).cong
    intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl
  have t := ResultOrder.present hx (h.dim hx) a (h.arrangement hx j hj)
  apply (ResultOrder.choose g hx t (ResultOrder.absent h hx)).congr
  intro i
  rw [Instance.decoded_eq]
  simp only [decide_eq_true_eq]
  rfl
end Computes
end
end BasisSampling.Program.Tape
