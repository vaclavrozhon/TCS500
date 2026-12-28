import ConsumeBits

/-! A first application of the bounded loop rule. Read a word bit
by bit and push its bits onto another word. Two such passes give
ordinary concatenation. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def accumulate (y z : ι → Bits) (i : ι) (k : ℕ) :=
  ((y i).take k).reverse ++ z i

lemma accum_size (hy : Sized L y) (hz : Sized L z) (e : κ → ι) (j : κ → ℕ) :
    Sized (fun i => L (e i)) (fun i => accumulate y z (e i) (j i)) := by
  refine ((Short.add hy hz).reindex e).below ?_
  intro i
  simp only [accumulate,List.length_append,List.length_reverse,List.length_take]
  exact Nat.add_le_add_right (min_le_right _ _) _

lemma drop_head (x : Bits) (j : Fin x.length) :
    ((x.drop j.val).head?).getD false = x[j.val] := by
  rw [List.drop_eq_getElem_cons j.isLt]
  rfl

theorem Computes.reverseAppend (h : Computes O L x y) (hz : Computes O L x z)
    (hx : Sized L x) : Computes O L x (fun i => (y i).reverse ++ z i) := by
  have hs : Sized (fun j : Steps y => L j.1) (fun j => accumulate y z j.1 j.2.val) :=
    accum_size h.size hz.size (fun j : Steps y => j.1) (fun j => j.2.val)
  have old : Sized (fun j : Steps y => L j.1)
      (fun j => pending y (accumulate y z) j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex h.size Sigma.fst).below (fun j => by simp)
  have he := Computes.refl (fun j : Steps y => O j.1) old
  have step : Computes (fun j : Steps y => O j.1) (fun j => L j.1)
      (fun j => pending y (accumulate y z) j.1 j.2.val)
      (fun j => accumulate y z j.1 (j.2.val+1)) := by
    apply ((he.left.test (fun b => b.getD false)).push old he.right).congr
    intro j
    rw [drop_head]
    unfold accumulate
    rw [List.take_succ_eq_append_getElem j.2.isLt,List.reverse_append]
    rfl
  have first : Computes O L x (fun i => accumulate y z i 0) := by simpa [accumulate] using hz
  have last : Sized L (fun i => accumulate y z i (y i).length) :=
    accum_size h.size hz.size id (fun i => (y i).length)
  simpa only [accumulate,List.take_length] using h.consume hx _ first hs last step

lemma Computes.reverse (h : Computes O L x y) (hx : Sized L x) :
    Computes O L x (fun i => (y i).reverse) :=
  (h.reverseAppend (Computes.constant O hx []) hx).congr (fun _ => List.append_nil _)

lemma Computes.append (h : Computes O L x y) (hz : Computes O L x z)
    (hx : Sized L x) : Computes O L x (fun i => y i ++ z i) :=
  ((h.reverse hx).reverseAppend hz hx).congr (fun i => by rw [List.reverse_reverse])
end
end BasisSampling.Program.Tape
