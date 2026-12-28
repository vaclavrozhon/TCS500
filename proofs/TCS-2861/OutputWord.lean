import TraceLoop

/-! The two continuations expect either another request for uniform
bits, or a stack of singleton masks ready for the greedy pass. One
word and one final linear pass suffice for both continuations. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def report (again : Bool) (x y : Bits) : Bits := again :: frame x.reverse y
def result (again : Bool) (x y : Bits) : Store 3 :=
  four x y [] (if again then [true] else []) [] false
def reset : Atomic 3 := fun _ _ _ => (idle 3,.submit)
def more (b : Bool) : Atomic 3 := fun _ _ _ =>
  (![.keep,.keep,.keep,if b then .push true else .keep],.wait)
def finish := seqBlock (atom reset)
  (branch haveBit
    (seqBlock (atom dropBit) (seqBlock (peel true) (atom (more true))))
    (seqBlock (atom dropBit) (seqBlock (peel true) (atom (more false)))))

variable {n : ℕ} {I : Subsets n → Prop}

lemma no_empty (hn : 0 < n) (I : Subsets n → Prop) : ask I [] = false := by
  rw [ask,decide_eq_false_iff_not]
  rintro ⟨S,hS,_⟩
  have he := congrArg List.length hS
  simp at he
  omega

lemma reset_exec (hn : 0 < n) (I : Subsets n → Prop) (b : Bool) (x : Bits) :
    Exec (atom reset) (ask I) (work x [] b) (work x [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl ?_ rfl
  · intro j
    rfl
  · exact no_empty hn I

lemma finish_more (D : Oracle) (b : Bool) (x y : Bits) :
    Exec (atom (more b)) D (four x y [] [] [] false) (result b x y) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> cases b <;> rfl

theorem finish_exec (hn : 0 < n) (I : Subsets n → Prop) (c b : Bool) (x y : Bits) :
    Exec finish (ask I) (work (report c x y) [] b) (result c x y)
      (3*x.length+6) := by
  have hp := peel_exec (ask I) false true x.reverse y []
  rw [List.reverse_reverse,List.length_reverse] at hp
  have hc := (drop_exec (ask I) false [] (frame x.reverse y) [] [] c).then_do
    (hp.then_do (finish_more (ask I) c x y))
  rw [show 3*x.length+6 = 1+((1+((3*x.length+2)+1))+1) by omega]
  apply (reset_exec hn I b (report c x y)).then_do
  cases c with
  | false => exact exec_branch_right (fun _ => rfl) hc
  | true => exact exec_branch_left (fun _ => rfl) hc
end
end BasisSampling.Program.Tape
