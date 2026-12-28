import RareCost

/-! Multiply a unary counter by the length of a preserved word. We use
stacks 0 and 2 alternately as source and destination, and stack 3 to
reverse the word on stack 1 during each pass. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Pass

def marks (n : ℕ) : Bits := List.replicate n false

def pair (s : Bool) (x y u v : Bits) : Store 3 :=
  if s then four x y u v [] false else four u y x v [] false

def markOne (s : Bool) : Atomic 3 := fun x _ _ =>
  let t := Edit.push ((x 1).getD false)
  (if s then ![.keep,.pop,.push false,t] else ![.push false,.pop,.keep,t],.wait)

def backOne : Atomic 3 := fun x _ _ =>
  (![.keep,.push ((x 3).getD false),.keep,.pop],.wait)

def decOne (s : Bool) : Atomic 3 := fun _ _ _ =>
  (if s then ![.pop,.keep,.keep,.keep] else ![.keep,.keep,.pop,.keep],.wait)

def markAll (s : Bool) := loop (nonempty 1) (atom (markOne s))
def backAll := loop (nonempty 3) (atom backOne)
def addLen (s : Bool) := seqBlock (atom (decOne s)) (seqBlock (markAll s) backAll)
def active (s : Bool) := nonempty (if s then 0 else 2)
def timesLen (s : Bool) := loop (active s) (addLen s)
def price (m k : ℕ) := (4*m+4)*k+1

variable (O : Oracle) (s : Bool)

lemma markStep (x y v : Bits) (a : ℕ) (i : Bool) :
    Exec (atom (markOne s)) O (pair s x (i::y) (marks a) v)
      (pair s x y (marks (a+1)) (i::v)) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases s <;> rfl)
  intro j; fin_cases j <;> cases s <;> rfl

lemma backStep (x y u v : Bits) (i : Bool) :
    Exec (atom backOne) O (pair s x y u (i::v))
      (pair s x (i::y) u v) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases s <;> rfl)
  intro j; fin_cases j <;> cases s <;> rfl

lemma decStep (x y u : Bits) (i : Bool) :
    Exec (atom (decOne s)) O (pair s (i::x) y u [])
      (pair s x y u []) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases s <;> rfl)
  intro j; fin_cases j <;> cases s <;> rfl

lemma markIter (x y v : Bits) (a : ℕ) :
    Iter (nonempty 1) (atom (markOne s)) O (pair s x y (marks a) v)
      (pair s x [] (marks (a+y.length)) (y.reverse++v)) (2*y.length+1) := by
  induction y generalizing v a with
  | nil => exact .stop (fun _ => by cases s <;> rfl)
  | cons i y ih =>
    have h := Iter.step (g := nonempty 1) (fun _ => by cases s <;> rfl)
      (markStep O s x y v a i) (ih (i::v) (a+1))
    simpa [show 1+(2*y.length+1)+1 = 2*(y.length+1)+1 by omega,
      show a+1+y.length = a+(y.length+1) by omega] using h

lemma backIter (x y u v : Bits) :
    Iter (nonempty 3) (atom backOne) O (pair s x y u v)
      (pair s x (v.reverse++y) u []) (2*v.length+1) := by
  induction v generalizing y with
  | nil => exact .stop (fun _ => by cases s <;> rfl)
  | cons i v ih =>
    have h := Iter.step (g := nonempty 3) (fun _ => by cases s <;> rfl)
      (backStep O s x y u v i) (ih (i::y))
    simpa [show 1+(2*v.length+1)+1 = 2*(v.length+1)+1 by omega] using h

lemma addExec (x y : Bits) (a : ℕ) (i : Bool) :
    Exec (addLen s) O (pair s (i::x) y (marks a) [])
      (pair s x y (marks (a+y.length)) []) (4*y.length+3) := by
  have h := (markIter O s x y [] a).exec
  simp only [List.append_nil] at h
  have g := (backIter O s x [] (marks (a+y.length)) y.reverse).exec
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at g
  rw [show 4*y.length+3 = 1+(2*y.length+1+(2*y.length+1)) by omega]
  exact (decStep O s x y _ i).then_do (h.then_do g)

lemma timesIter (x y : Bits) (a : ℕ) :
    Iter (active s) (addLen s) O (pair s x y (marks a) [])
      (pair s [] y (marks (a+y.length*x.length)) []) (price y.length x.length) := by
  induction x generalizing a with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero,price,zero_add]
    exact .stop (fun _ => by cases s <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g := active s) (fun _ => by cases s <;> rfl)
      (addExec O s x y a i) (ih (a+y.length))
    rw [List.length_cons,show a+y.length*(x.length+1) = a+y.length+y.length*x.length by ring,
      show price y.length (x.length+1) = (4*y.length+3)+price y.length x.length+1 by unfold price; ring]
    exact h

lemma timesExec (k : ℕ) (y : Bits) :
    Exec (timesLen s) O (pair s (marks k) y [] [])
      (pair s [] y (marks (y.length*k)) []) (price y.length k) := by
  simpa only [timesLen,marks,List.length_replicate,zero_add,List.replicate_zero] using
    (timesIter O s (marks k) y 0).exec

end Rare
end
end BasisSampling.Program
