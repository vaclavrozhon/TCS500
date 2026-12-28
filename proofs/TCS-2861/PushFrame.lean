import FrameWord

/-! The auxiliary stack can store a word in either direction.
The flag controls whether we retain a second copy for immediate use. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def terminator : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.push false],.wait)
def marker : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.push true],.wait)
def capture (copy : Bool) : Atomic 3 := fun v _ _ =>
  let p := Edit.push ((v (if copy then 0 else 1)).getD false)
  (if copy then ![.pop,p,.keep,p] else ![.keep,.pop,.keep,p],.wait)

def remaining (copy : Bool) := nonempty (if copy then 0 else 1)
def captureBit (copy : Bool) := seqBlock (atom (capture copy)) (atom marker)
def stash (copy : Bool) :=
  seqBlock (atom terminator) (loop (remaining copy) (captureBit copy))

def st (copy : Bool) (x y v : Bits) (b : Bool) :=
  if copy then four x y [] v [] b else four y x [] v [] b
def echoed (copy : Bool) (x : Bits) := if copy then x else []

variable (D : Oracle) (b c : Bool)

lemma begin_stash (u y v : Bits) :
    Exec (atom terminator) D (st c u y v b) (st c u y (false::v) b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
  intro j; fin_cases j <;> cases c <;> rfl

lemma capture_one (u y v : Bits) (i : Bool) :
    Exec (captureBit c) D (st c (i::u) y v b)
      (st c u (echoed c [i] ++ y) (true::i::v) b) 2 := by
  refine Exec.then_do (t:=1) (u:=1) (b:=st c u (echoed c [i] ++ y) (i::v) b) ?_ ?_
  all_goals
    apply exec_atom
    intro r
    refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
    intro j; fin_cases j <;> cases c <;> rfl

lemma capture_iter (x y u v : Bits) :
    Iter (remaining c) (captureBit c) D (st c x y (frame u v) b)
      (st c [] (echoed c x.reverse ++ y) (frame (x.reverse++u) v) b)
      (3*x.length+1) := by
  induction x generalizing y u with
  | nil =>
    simp only [List.reverse_nil,show echoed c [] = [] by cases c <;> rfl,List.nil_append]
    exact .stop (fun _ => by cases c <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g:=remaining c) (fun _ => by cases c <;> rfl)
      (capture_one D b c x y (frame u v) i) (ih (echoed c [i] ++ y) (i::u))
    have he : echoed c (x.reverse ++ [i]) ++ y =
        echoed c x.reverse ++ (echoed c [i] ++ y) := by cases c <;> simp [echoed]
    rw [List.reverse_cons,he,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 2+(3*x.length+1)+1 by omega]
    exact h

theorem stash_exec (x y v : Bits) :
    Exec (stash c) D (st c x y v b)
      (st c [] (echoed c x.reverse ++ y) (frame x.reverse v) b) (3*x.length+2) := by
  have h := (begin_stash D b c x y v).then_do (capture_iter D b c x y [] v).exec
  simpa only [stash,frame,List.append_nil,show 1+(3*x.length+1) = 3*x.length+2 by omega] using h
end
end BasisSampling.Program.Tape
