import PopFrame

/-! Machinery for running two programs on the same input while
preserving any words stacked by surrounding programs. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def save := seqBlock (loop (nonempty 1) (atom moveOut)) (stash true)
def swap := seqBlock (unstash false)
  (seqBlock (stash false) (loop (nonempty 0) (atom moveIn)))
def assemble := seqBlock (atom (Stream.tag false)) (unstash true)

variable (D : Oracle) (b : Bool)

lemma save_exec (x v : Bits) :
    Exec save D (work x v b) (work x (frame x v) b) (5*x.length+3) := by
  have hh := (out_iter D b [] x [] v).exec
  rw [List.append_nil] at hh
  have h := stash_exec D b true x.reverse [] v
  simp only [echoed,if_true,List.reverse_reverse,List.append_nil,List.length_reverse] at h
  rw [show 5*x.length+3 = (2*x.length+1)+(3*x.length+2) by omega]
  exact hh.then_do h

lemma swap_exec (x y v : Bits) :
    Exec swap D (work y (frame x v) b) (work x (frame y.reverse v) b)
      (6*x.length+3*y.length+5) := by
  have hh := unstash_exec D b false x y v
  have hs := stash_exec D b false y x.reverse v
  have h := (in_iter D b x.reverse [] [] (frame y.reverse v)).exec
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  rw [show 6*x.length+3*y.length+5 = (4*x.length+2)+((3*y.length+2)+(2*x.length+1)) by omega]
  exact hh.then_do (hs.then_do h)

lemma prefix_exec (x v : Bits) (i : Bool) :
    Exec (atom (Stream.tag i)) D (work x v b) (work (i::x) v b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma assemble_exec (x y v : Bits) :
    Exec assemble D (work y (frame x.reverse v) b) (work (frame x y) v b)
      (4*x.length+3) := by
  have h := unstash_exec D b true x.reverse y v
  rw [List.reverse_reverse,List.length_reverse] at h
  rw [show 4*x.length+3 = 1+(4*x.length+2) by omega]
  exact (prefix_exec D b y _ false).then_do h
end
end BasisSampling.Program.Tape
