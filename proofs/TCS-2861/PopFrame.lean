import PushFrame

/-! Pop exactly one framed word. In the first mode we recover a
raw word on the empty stack zero. In the second mode we prepend
a framed word to the answer left on stack one. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def topFlag : Guard 3 := fun x _ _ => (x 3).getD false
def takeFlag : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.pop],.wait)
def takeBit (packed : Bool) : Atomic 3 := fun x _ _ =>
  let t := Edit.push ((x 3).getD false)
  (if packed then ![.keep,t,.keep,.pop] else ![t,.keep,.keep,.pop],.wait)
def lead (packed : Bool) : Atomic 3 := fun _ _ _ =>
  (![.keep,if packed then .push true else .keep,.keep,.keep],.wait)
def takePair (packed : Bool) :=
  seqBlock (atom takeFlag) (seqBlock (atom (takeBit packed)) (atom (lead packed)))
def unstash (packed : Bool) := seqBlock (loop topFlag (takePair packed)) (atom takeFlag)

def dest (packed : Bool) (x y v : Bits) (b : Bool) : Store 3 :=
  if packed then four [] (frame x y) [] v [] b else four x y [] v [] b

variable (D : Oracle) (b c : Bool)

lemma flag_exec (x y v : Bits) (i : Bool) :
    Exec (atom takeFlag) D (dest c x y (i::v) b) (dest c x y v b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
  intro j; fin_cases j <;> cases c <;> rfl

lemma take_pair (x y v : Bits) (i : Bool) :
    Exec (takePair c) D (dest c x y (true::i::v) b)
      (dest c (i::x) y v b) 3 := by
  let a := if c then four [] (i::frame x y) [] v [] b else four (i::x) y [] v [] b
  refine (flag_exec D b c x y (i::v) true).then_do
    (Exec.then_do (b:=a) (t:=1) (u:=1) ?_ ?_)
  all_goals
    apply exec_atom
    intro r
    refine store_eq ?_ ?_ ?_ ?_ <;> try (cases c <;> rfl)
    intro j; fin_cases j <;> cases c <;> rfl

lemma pop_iter (x y u v : Bits) :
    Iter topFlag (takePair c) D (dest c u y (frame x v) b)
      (dest c (x.reverse++u) y (false::v) b) (4*x.length+1) := by
  induction x generalizing u with
  | nil => exact .stop (fun _ => by cases c <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g:=topFlag) (fun _ => by cases c <;> rfl)
      (take_pair D b c u y (frame x v) i) (ih (i::u))
    simpa [frame,show 3+(4*x.length+1)+1 = 4*(x.length+1)+1 by omega] using h

theorem unstash_exec (x y v : Bits) :
    Exec (unstash c) D (dest c [] y (frame x v) b)
      (dest c x.reverse y v b) (4*x.length+2) := by
  have h := (pop_iter D b c x y [] v).exec
  rw [List.append_nil] at h
  exact h.then_do (flag_exec D b c _ _ _ false)
end
end BasisSampling.Program.Tape
