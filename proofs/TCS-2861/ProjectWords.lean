import PeelWord

/-! Extracting either half of a framed pair has a linear bound.
The size conditions follow from the size of the whole code. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def leftSide := seqBlock (peel true) (seqBlock clear (loop (nonempty 0) (atom moveIn)))

lemma left_exec (D : Oracle) (b : Bool) (x y v : Bits) :
    Exec leftSide D (work (frame x y) v b) (work x v b)
      (5*x.length+2*y.length+4) := by
  have hh := (clear_iter D b x.reverse y [] v).exec
  have hp := (in_iter D b x.reverse [] [] v).exec
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hp
  rw [show 5*x.length+2*y.length+4 = (3*x.length+2)+((2*y.length+1)+(2*x.length+1)) by omega]
  exact (peel_exec D b true x y v).then_do (hh.then_do hp)

lemma halves (h : Sized L (fun i => frame (x i) (y i))) :
    Sized L x ∧ Sized L y := by
  constructor
  · exact Short.below h (fun i => by rw [frame_length]; omega)
  · exact Short.below h (fun i => by rw [frame_length]; omega)

lemma Computes.left (h : Computes O L x (fun i => frame (y i) (z i))) :
    Computes O L x y := by
  obtain ⟨hy,hz⟩ := halves h.size
  have ht := (((Short.const L 5).mul hy).add ((Short.const L 2).mul hz)).add (.const L 4)
  exact h.seq ⟨hy,_,inferInstance,leftSide,_,ht,
    fun i v b => ⟨b,_,le_rfl,left_exec (O i) b (y i) (z i) v⟩⟩

lemma Computes.right (h : Computes O L x (fun i => frame (y i) (z i))) :
    Computes O L x z := by
  obtain ⟨hy,hz⟩ := halves h.size
  have ht := ((Short.const L 3).mul hy).add (.const L 2)
  exact h.seq ⟨hz,_,inferInstance,peel false,_,ht,
    fun i v b => ⟨b,_,le_rfl,peel_exec (O i) b false (y i) (z i) v⟩⟩
end
end BasisSampling.Program.Tape
