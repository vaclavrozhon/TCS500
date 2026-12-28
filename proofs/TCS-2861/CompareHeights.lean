import RowStore

/-! Testing equality of affine functions and projecting the head
coordinate. Equality is a coefficientwise test, including the bias. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma same_decision {P Q : Prop} {d : Decidable P} {e : Decidable Q} (h : P ↔ Q) :
    @decide P d = @decide Q e :=
  Bool.eq_iff_iff.mpr ((@decide_eq_true_eq P d).to_iff.trans
    (h.trans (@decide_eq_true_eq Q e).to_iff.symm))

lemma Fraction.same {a b : ι → ℚ} (u : Fraction O L x a) (v : Fraction O L x b) (hx : Sized L x) :
    Gate O L x (fun i => decide (a i = b i)) := by
  apply ((u.less v hx).two (v.less u hx) hx (fun a b => !a && !b)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

namespace Form
lemma congr {u v : ∀ i, Row (n i)} (h : Form O L x u) (e : ∀ i, u i = v i) :
    Form O L x v := (funext e : u = v) ▸ h

lemma same {a b : ∀ i, Row (n i)} (h : Form O L x a) (v : Form O L x b)
    (hx : Sized L x) (hn : Unary O L x n) :
    Gate O L x (fun i => decide (a i = b i)) := by
  have E := h.1.same v.1 hx
  refine Gate.cong (E.two (Gate.allFin hx hn
    (fun i j => (a i).coef j = (b i).coef j) ?_) hx (· && ·)) ?_
  · intro κ p j w hw hi hc
    apply ((h.2 p j hw hi hc).same (v.2 p j hw hi hc) hw).cong
    intro i; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hb,hc⟩
      exact (Row.mk.injEq _ _ _ _).mpr ⟨hb,funext hc⟩
    · intro he; simp [he]

variable {u : ∀ i, Row (n i + 1)}
lemma top (h : Form O L x u) (hx : Sized L x) :
    Fraction O L x (fun i => (u i).coef 0) :=
  h.2 id (fun _ => 0) hx (Computes.refl O hx) (Unary.constant O hx 0)

lemma drop (h : Form O L x u) : Form O L x (fun i => (u i).drop) := by
  refine ⟨h.1,?_⟩
  intro κ p j w hw hi hc
  exact h.2 p (fun i => (j i).succ) hw hi hc.succ

lemma root (h : Form O L x u) (hx : Sized L x) : Form O L x (fun i => (u i).root) :=
  h.drop.times (((h.top hx).inv hx).neg hx) hx
end Form

namespace Deck
variable {a : ∀ i, ArrayOf (n i) (k i)}

lemma cons (h : Deck O L x a) {u : ∀ i, Row (n i)} (v : Form O L x u)
    (hx : Sized L x) (hn : Unary O L x n) :
    Deck O L x (fun i => Fin.cons (u i) (a i)) := by
  apply (Computes.pair (v.word hx hn) (show Computes O L x (fun i => deckWord (a i)) from h) hx).congr
  intro i
  simp only [deckWord,tab,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,rows_cons]

lemma first (h : Deck O L x a) (hx : Sized L x) (hn : Unary O L x n) (hk : Unary O L x k)
    (j : ∀ i, Fin (k i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (earliest (a i) (j i))) := by
  have v := h.get hx j hj
  refine Gate.cong (Gate.allFin hx hk
    (fun i l => l < j i → a i l ≠ a i (j i)) ?_) ?_
  · intro κ p l w hw hi hc
    have H := (h.pull p hi).get hw l hc
    have t := H.same (v.pull p hi) hw (hi.seq (hn.reindex p))
    have u := hc.lt (hi.seq (hj.reindex p)) hw
    apply (Gate.implies u (t.map (!·)) hw).cong
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Fin.lt_def]
    simp [imp_iff_not_or]
  · intro i
    exact same_decision Iff.rfl

end Deck
end
end BasisSampling.Program.Tape
