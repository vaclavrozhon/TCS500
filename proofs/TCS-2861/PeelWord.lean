import PairWords

/-! Drop the leading frame. Either discard its contents or keep
them reversed on the free stack for further use. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def haveBit : Guard 3 := fun x _ _ => (x 1).getD false
def dropBit : Atomic 3 := fun _ _ _ => (![.keep,.pop,.keep,.keep],.wait)
def readBit (c : Bool) : Atomic 3 :=
  fun x _ _ => (![if c then .push ((x 1).getD false) else .keep,.pop,.keep,.keep],.wait)
def readOne (c : Bool) := seqBlock (atom dropBit) (atom (readBit c))
def peel (c : Bool) := seqBlock (loop haveBit (readOne c)) (atom dropBit)
def clear := loop (nonempty 1) (atom dropBit)

variable (D : Oracle) (b c : Bool)

lemma drop_exec (u x w v : Bits) (i : Bool) :
    Exec (atom dropBit) D (four u (i::x) w v [] b) (four u x w v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma read_bit (u x v : Bits) (i : Bool) :
    Exec (atom (readBit c)) D (four u (i::x) [] v [] b) (four (echoed c [i] ++ u) x [] v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> cases c <;> rfl

lemma peel_iter (u x y v : Bits) :
    Iter haveBit (readOne c) D (four u (frame x y) [] v [] b)
      (four (echoed c x.reverse ++ u) (false::y) [] v [] b) (3*x.length+1) := by
  induction x generalizing u with
  | nil =>
    rw [List.reverse_nil,show echoed c [] = [] by cases c <;> rfl,List.nil_append]
    exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g:=haveBit) (P:=readOne c) (fun _ => rfl)
      ((drop_exec D b u (i::frame x y) [] v true).then_do (read_bit D b c u _ v i))
      (ih (echoed c [i]++u))
    have he : echoed c (x.reverse ++ [i]) ++ u =
        echoed c x.reverse ++ (echoed c [i] ++ u) := by cases c <;> simp [echoed]
    rw [List.reverse_cons,he,List.length_cons,show 3*(x.length+1)+1 = 2+(3*x.length+1)+1 by omega]
    exact h

lemma peel_exec (x y v : Bits) :
    Exec (peel c) D (work (frame x y) v b) (four (echoed c x.reverse) y [] v [] b)
      (3*x.length+2) := by
  have h := (peel_iter D b c [] x y v).exec
  rw [List.append_nil] at h
  exact h.then_do (drop_exec D b _ y [] v false)

lemma clear_iter (u x w v : Bits) :
    Iter (nonempty 1) (atom dropBit) D (four u x w v [] b)
      (four u [] w v [] b) (2*x.length+1) := by
  induction x with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g:=nonempty 1) (fun _ => rfl) (drop_exec D b u x w v i) ih
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h
end
end BasisSampling.Program.Tape
