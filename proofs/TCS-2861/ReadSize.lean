import Substring

/-! Reading the length field in the problem's self-delimiting code.
For every leading one, place a zero on the counter. Stop at the
first zero, leaving the complete data field untouched. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

open Rare
def countHeader : Atomic 3 := fun _ _ _ => (![.push false,.pop,.keep,.keep],.wait)
def readSize := seqBlock (loop haveBit (atom countHeader))
  (seqBlock clear (loop (nonempty 0) (atom moveIn)))

variable (D : Oracle) (b : Bool)

lemma count_one (u y v : Bits) :
    Exec (atom countHeader) D (four u (true::y) [] v [] b)
      (four (false::u) y [] v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma count_iter (k a : ℕ) (y v : Bits) :
    Iter haveBit (atom countHeader) D
      (four (marks a) (List.replicate k true ++ false::y) [] v [] b)
      (four (marks (a+k)) (false::y) [] v [] b) (2*k+1) := by
  induction k generalizing a with
  | zero => exact .stop (fun _ => rfl)
  | succ k ih =>
    have h := Iter.step (g:=haveBit) (fun _ => rfl)
      (count_one D b (marks a) (List.replicate k true ++ false::y) v) (ih (a+1))
    rw [show a+(k+1)=a+1+k by omega,show 2*(k+1)+1 = 1+(2*k+1)+1 by omega]
    exact h

lemma size_exec (k : ℕ) (y v : Bits) :
    Exec readSize D (work (List.replicate k true ++ false::y) v b)
      (work (marks k) v b) (4*k+2*y.length+5) := by
  have hc := (count_iter D b k 0 y v).exec
  rw [zero_add] at hc
  have hh := (clear_iter D b (marks k) (false::y) [] v).exec
  rw [List.length_cons] at hh
  have hp := (in_iter D b (marks k) [] [] v).exec
  simp only [marks,List.reverse_replicate,List.length_replicate,List.append_nil] at hp
  rw [show 4*k+2*y.length+5=(2*k+1)+((2*(y.length+1)+1)+(2*k+1)) by omega]
  exact hc.then_do (hh.then_do hp)

lemma Computes.header (h : Computes O L x (fun i => List.replicate (f i) true ++ false::y i)) :
    Unary O L x f := by
  have hf : Short L f := Short.below h.size (fun i => by simp)
  have hy : Sized L y := Short.below h.size (fun i => by simp; omega)
  apply h.seq
  refine ⟨?_,_,inferInstance,readSize,_,
    (((Short.const L 4).mul hf).add ((Short.const L 2).mul hy)).add (.const L 5),
    fun i v c => ⟨c,_,le_rfl,size_exec (O i) c (f i) (y i) v⟩⟩
  simpa only [Sized,marks,List.length_replicate] using hf
end
end BasisSampling.Program.Tape
