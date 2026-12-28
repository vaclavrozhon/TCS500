import LengthProduct

/-! A fixed controller constructs the unary length (L+2)^3 from the
actual L bits of input. The original word is preserved in stack 1. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Pass

def pad : Atomic 3 := fun _ _ _ => (![.push false,.keep,.keep,.keep],.wait)
def strip : Atomic 3 := fun _ _ _ => (![.keep,.pop,.keep,.keep],.wait)
def go : Atomic 3 := fun x _ _ =>
  (![.pop,.keep,.keep,.push ((x 0).getD false)],.wait)
def count : Atomic 3 := fun x _ _ =>
  (![.push false,.push ((x 3).getD false),.keep,.pop],.wait)
def readInput := loop (nonempty 0) (atom go)
def seed := loop (nonempty 3) (atom count)
def twice (a : Atomic 3) := seqBlock (atom a) (atom a)
def padded (x : Bits) : Bits := false::false::x
def place := seqBlock readInput seed
def raiseCube := seqBlock (timesLen true) (timesLen false)
def setup := seqBlock (twice pad) (seqBlock place (seqBlock raiseCube (twice strip)))
def setupTime (L : ℕ) :=
  let m := L+2
  2+((2*m+1+(2*m+1))+(price m m+price m (m^2)+2))

variable (O : Oracle)

lemma goExec (i : Bool) (x v : Bits) :
    Exec (atom go) O (four (i::x) [] [] v [] false)
      (four x [] [] (i::v) [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma countExec (i : Bool) (a : ℕ) (y v : Bits) :
    Exec (atom count) O (four (marks a) y [] (i::v) [] false)
      (four (marks (a+1)) (i::y) [] v [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma readIter (x v : Bits) :
    Iter (nonempty 0) (atom go) O (four x [] [] v [] false)
      (four [] [] [] (x.reverse++v) [] false) (2*x.length+1) := by
  induction x generalizing v with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have h := Iter.step (g := nonempty 0) (fun _ => rfl) (goExec O i x v) (ih (i::v))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h

lemma seedIter (a : ℕ) (y v : Bits) :
    Iter (nonempty 3) (atom count) O (four (marks a) y [] v [] false)
      (four (marks (a+v.length)) (v.reverse++y) [] [] [] false) (2*v.length+1) := by
  induction v generalizing a y with
  | nil => exact .stop (fun _ => rfl)
  | cons i v ih =>
    have h := Iter.step (g := nonempty 3) (fun _ => rfl) (countExec O i a y v) (ih (a+1) (i::y))
    simpa [show 1+(2*v.length+1)+1 = 2*(v.length+1)+1 by omega,
      show a+1+v.length = a+(v.length+1) by omega] using h

lemma placeExec (x : Bits) :
    Exec place O (four x [] [] [] [] false) (four (marks x.length) x [] [] [] false)
      (2*x.length+1+(2*x.length+1)) := by
  have h := (readIter O x []).exec
  have g := (seedIter O 0 [] x.reverse).exec
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,zero_add] at h g
  exact h.then_do g

lemma cubeExec (x : Bits) :
    Exec raiseCube O (four (marks x.length) x [] [] [] false)
      (four (marks (x.length^3)) x [] [] [] false) (price x.length x.length+price x.length (x.length^2)) := by
  have h := timesExec O true x.length x
  have g := timesExec O false (x.length^2) x
  rw [←sq] at h
  rw [show x.length*x.length^2 = x.length^3 by ring] at g
  exact h.then_do g

lemma padExec (x : Bits) :
    Exec (atom pad) O (four x [] [] [] [] false) (four (false::x) [] [] [] [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma stripExec (u x : Bits) :
    Exec (atom strip) O (four u (false::x) [] [] [] false) (four u x [] [] [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

theorem setup_exec (x : Bits) :
    Exec setup O (init 3 x) (buffer x false (marks ((x.length+2)^3))) (setupTime x.length) := by
  have h : init 3 x = four x [] [] [] [] false := by
    refine store_eq ?_ rfl rfl rfl
    intro j; fin_cases j <;> rfl
  rw [h]
  have f := (padExec O x).then_do (padExec O (false::x))
  have g := (stripExec O (marks ((padded x).length^3)) (false::x)).then_do
    (stripExec O _ x)
  exact f.then_do ((placeExec O (padded x)).then_do ((cubeExec O (padded x)).then_do g))

end Rare
end
end BasisSampling.Program
