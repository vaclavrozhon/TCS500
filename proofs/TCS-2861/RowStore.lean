import RationalProduct

/-! A row is a constant followed by a table of coefficients. All rows
are stored, including repetitions, so each projection keeps the same
number of addresses. -/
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

def formWord {n : ℕ} (u : Row n) :=
  frame (ratWord u.bias) (tab (fun j => ratWord (u.coef j)))

def deckWord {n k : ℕ} (p : ArrayOf n k) :=
  tab (fun j => formWord (p j))

def Deck (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {n k : ι → ℕ}
    (p : ∀ i, ArrayOf (n i) (k i)) :=
  Table O L x (fun i j => formWord (p i j))

lemma Form.word {u : ∀ i, Row (n i)} (h : Form O L x u) (hx : Sized L x) (hn : Unary O L x n) :
    Computes O L x (fun i => formWord (u i)) := by
  refine Computes.pair (h.1.word hx) (Table.make hx hn ?_) hx
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).word hw

lemma Computes.form {u : ∀ i, Row (n i)} (h : Computes O L x (fun i => formWord (u i))) :
    Form O L x u := by
  refine ⟨h.left.fraction,?_⟩
  have t : Table O L x (fun i j => ratWord ((u i).coef j)) := h.right
  intro κ p j w hw hi hc
  exact ((t.pull p hi).read hw j hc).fraction

namespace Deck
variable {a : ∀ i, ArrayOf (n i) (k i)}

lemma size (h : Deck O L x a) : Sized L (fun i => deckWord (a i)) :=
  Computes.size h

lemma bounded (hn : Short L n) (hk : Short L k) (hb : Short L b)
    (h : ∀ i j, (a i j).Bounded (b i)) : Sized L (fun i => deckWord (a i)) := by
  apply tab_size hk
  intro κ p j
  apply sized_frame
  · exact rat_short (hb.reindex p) (fun i => (h _ _).1)
  · apply tab_size (hn.reindex p)
    intro μ q l
    exact rat_short ((hb.reindex p).reindex q) (fun i => (h _ _).2 _)

lemma make (hx : Sized L x) (hn : Unary O L x n) (hk : Unary O L x k)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (k (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Deck O L x a := by
  apply Table.make hx hk
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw (hi.seq (hn.reindex p))

lemma pull (h : Deck O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Deck (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  Table.pull h p hi

lemma get (h : Deck O L x a) (hx : Sized L x)
    (j : ∀ i, Fin (k i)) (hj : Unary O L x (fun i => (j i).val)) :
    Form O L x (fun i => a i (j i)) :=
  (Table.read h hx j hj).form

end Deck
end
end BasisSampling.Program.Tape
