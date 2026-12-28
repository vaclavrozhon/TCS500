import FieldList

/-! Generating a sequence from a uniform field computation, and
reading any given entry by its index. The size estimate follows
from the machine that constructs an arbitrary field. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare
variable {l : ι → List Bits}

def Fields (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (l : ι → List Bits) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (l (p t)).length) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => (l (p i))[j i])

lemma Fields.size (h : Fields O L x l) (hx : Sized L x)
    (hn : Short L (fun i => (l i).length)) :
    Sized L (fun i => rows (l i)) := by
  let p : (Σ i, Fin (l i).length) → ι := Sigma.fst
  let j := fun t : Σ i, Fin (l i).length => t.2.val
  have hj : Short (fun t => L (p t)) j := (hn.reindex p).below (fun t => t.2.isLt.le)
  have hw := sized_frame (Short.reindex hx p) (marks_size hj)
  have hh := Computes.refl (fun t => O (p t)) hw
  exact bounded_rows hn (h p (fun t => t.2) hw hh.left hh.right).size

lemma Fields.make (h : Fields O L x l) (hx : Sized L x)
    (hn : Unary O L x (fun i => (l i).length)) :
    Computes O L x (fun i => rows (l i)) := by
  have hh := h.size hx hn.short
  have e : Computes O L x (fun i => lastRows (l i) (l i).length) := by
    apply hn.forNat hx (fun i j => lastRows (l i) j)
    · apply (Computes.constant O hx []).congr
      intro i; simp [lastRows,rows_nil]
    · intro κ p j _
      exact (Short.reindex hh p).below (fun t => rows_drop _ _)
    · intro κ p j hj w hw hi hc hs
      let a := fun t => (⟨(l (p t)).length-(j t+1),by have := hj t; omega⟩ :
        Fin (l (p t)).length)
      have hd := ((hn.reindex p).after hi).sub hc.succ hw
      apply ((h p a hw hi hd).pair hs hw).congr
      intro t; exact (lastRows_next _ _ (hj t)).symm
  exact e.congr (fun _ => by simp [lastRows])

lemma Computes.nth (h : Computes O L x (fun i => rows (l i))) (hx : Sized L x)
    (j : ∀ i, Fin (l i).length) (hj : Unary O L x (fun i => (j i).val)) :
    Computes O L x (fun i => (l i)[j i]) := by
  have e : Computes O L x (fun i => rows ((l i).drop (j i).val)) := by
    apply hj.forNat hx (fun i r => rows ((l i).drop r))
    · simpa only [List.drop_zero] using h
    · intro κ p r _
      exact (Short.reindex h.size p).below (fun t => rows_drop _ _)
    · intro κ p r hr w hw hi hc hs
      exact (hs.congr (fun t => rows_open _ _ ((hr t).trans (j (p t)).isLt))).right
  exact (e.congr (fun i => rows_open _ _ (j i).isLt)).left
end
end BasisSampling.Program.Tape
