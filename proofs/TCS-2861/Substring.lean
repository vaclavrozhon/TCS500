import UnaryLength

/-! Compute variable substrings by consuming a unary counter.
The words are allowed to be shorter than the requested substring. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

open Rare

lemma Computes.dropBy (h : Computes O L x y) (hf : Unary O L x f) (hx : Sized L x) :
    Computes O L x (fun i => (y i).drop (f i)) := by
  let z := fun i => marks (f i)
  let s := fun i (j : ℕ) => (y i).drop j
  have hs : Sized (fun j : Steps z => L j.1) (fun j => s j.1 j.2.val) :=
    (Short.reindex h.size Sigma.fst).below (fun j => by simp [s])
  have hd : Sized L (fun i => s i (z i).length) :=
    Short.below h.size (fun i => by simp [s])
  have hp : Sized (fun j : Steps z => L j.1)
      (fun j => pending z s j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex (Computes.size hf) Sigma.fst).below (fun j => by simp [z])
  have hi : Computes O L x (fun i => s i 0) := by simpa [s] using h
  have hb : Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => pending z s j.1 j.2.val) (fun j => s j.1 (j.2.val+1)) := by
    apply (Computes.refl (fun j : Steps z => O j.1) hp).right.tail.congr
    intro j
    simp [s,List.tail_drop]
  simpa only [s,z,marks,List.length_replicate] using Computes.consume hf hx s hi hs hd hb

lemma Unary.sub (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => f i - g i) := by
  apply (Computes.dropBy h k hx).congr
  intro i
  simp [marks,List.drop_replicate]

lemma Computes.takeBy (h : Computes O L x y) (hf : Unary O L x f) (hx : Sized L x) :
    Computes O L x (fun i => (y i).take (f i)) := by
  apply (((h.reverse hx).dropBy ((h.length hx).sub hf hx) hx).reverse hx).congr
  intro i
  rw [←List.reverse_take,List.reverse_reverse]
end
end BasisSampling.Program.Tape
