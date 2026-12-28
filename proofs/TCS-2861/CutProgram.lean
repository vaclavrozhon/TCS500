import FirstCoordinate

/-! Computing the cut and retaining the best prefix after a pass.
Both the gradient and the coordinate test have polynomial clocks. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize
variable {F : ∀ i, Subsets (f i) → ℤ}

lemma cut_entry {n : ℕ} (u : Subsets n → ℤ) (e : Frame n) (j : Fin n) :
    Minimize.oracle u e j =
      if (outside e).Nonempty then
        if j ∈ outside e ∧ ¬((outside e).filter (fun k => k < j)).Nonempty then
          if e.b j < 0 then -1 else 1
        else 0
      else gradient u (arrange e) j := by
  by_cases hh : (outside e).Nonempty
  · rw [Minimize.oracle,dif_pos hh,if_pos hh,coordinateCut]
    simp only [first_iff _ _ hh]
    by_cases hj : j = (outside e).min' hh
    · simp [hj]
    simp [hj]
  rw [Minimize.oracle,dif_neg hh,if_neg hh]

lemma Values.cut (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (he : Ellipse O L x E) :
    Vec O L x (fun i => Minimize.oracle (F i) (E i)) := by
  have ht := he.out hx hn
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  have out := ht.pull p hi
  have eb := he.pull p hi
  have n := (hn.reindex p).after hi
  have v := Values.slope (a:=fun t => F (p t)) (σ:=fun t => arrange (E (p t)))
    (h.pull p hi) hw n (eb.order n) j hc
  have sgn := (eb.1.get hw j hc).1.pickInt hw (Signed.constant _ hw (-1))
    (Signed.constant _ hw 1)
  have coord := (out.first hw j hc).pickInt hw sgn (Signed.constant _ hw 0)
  apply ((out.any hw).pickInt hw coord v).congr
  intro i
  simp only [decide_eq_true_eq,cut_entry]

def optWord {n : ℕ} (z : Frame n × Subsets n) :=
  frame (ellipseWord z.1) (setBits z.2)

lemma Values.update (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (he : Ellipse O L x E) {S : ∀ i, Subsets (f i)} (hs : Mask O L x S) :
    Computes O L x (fun i => optWord ((E i).next (Minimize.oracle (F i) (E i)),
      better (F i) (S i) (scan (F i) (arrange (E i)) (f i)))) := by
  have new := he.move hx hn (h.cut hx hn he)
  have best := h.search (σ:=fun i => arrange (E i)) hx hn (he.order hn)
  exact (new.word hx).pair (h.best hx hs best) hx
end
end BasisSampling.Program.Tape
