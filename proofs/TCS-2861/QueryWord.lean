import TwoComputations

/-! Submit a complete word to the independence oracle. The query
port reverses its pending buffer at submission, so the loop reads
the input from first to last. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def queryBit : Atomic 3 := fun x _ _ =>
  (![.keep,.pop,.keep,.keep],.queryBit ((x 1).getD false))
def response : Atomic 3 := fun _ b _ => (![.keep,.push b,.keep,.keep],.wait)
def query := seqBlock (loop (nonempty 1) (atom queryBit)) (seqBlock submit (atom response))

variable (D : Oracle) (b : Bool)

lemma enqueue (x w v : Bits) (i : Bool) :
    Exec (atom queryBit) D (four [] (i::x) [] v w b) (four [] x [] v (i::w) b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma queue_iter (x w v : Bits) :
    Iter (nonempty 1) (atom queryBit) D (four [] x [] v w b)
      (four [] [] [] v (x.reverse++w) b) (2*x.length+1) := by
  induction x generalizing w with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g:=nonempty 1) (fun _ => rfl) (enqueue D b x w v i) (ih (i::w))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h

lemma respond (x v : Bits) :
    Exec (seqBlock submit (atom response)) D (four [] [] [] v x.reverse b)
      (work [D x] v (D x)) 2 := by
  refine Exec.then_do (b:=work [] v (D x)) (t:=1) (u:=1) ?_ ?_
  · apply exec_atom
    intro r
    refine store_eq ?_ rfl ?_ rfl
    · intro j; rfl
    · exact congrArg D (List.reverse_reverse x)
  · apply exec_atom
    intro r
    refine store_eq ?_ rfl rfl rfl
    intro j; fin_cases j <;> rfl

theorem query_exec (x v : Bits) :
    Exec query D (work x v b) (work [D x] v (D x)) (2*x.length+3) := by
  have hh := (queue_iter D b x [] v).exec
  rw [List.append_nil] at hh
  exact hh.then_do (respond D b x v)

lemma Computes.ask (h : Computes O L x y) :
    Computes O L x (fun i => [O i (y i)]) := by
  apply h.seq
  exact ⟨Short.const L 1,_,inferInstance,query,_,
    ((Short.const L 2).mul h.size).add (.const L 3),
    fun i v c => ⟨_,_,le_rfl,query_exec (O i) c (y i) v⟩⟩
end
end BasisSampling.Program.Tape
