import Deterministic
/-! An actual greedy pass in the platform's bit and oracle model.
Tape zero is a sequence of masks. Tape one holds the current independent
set. The other two retain both alternatives until the answer arrives. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pass

def four (x y u v p : Bits) (b : Bool) (out : Bits := []) : Store 3 :=
  ⟨![x,y,u,v],p,b,out⟩

def takeOr (x y : Bits) : Bits := List.zipWith (· || ·) x y
def nonempty (i : Reg 3) : Guard 3 := fun x _ _ => (x i).isSome
def scanOne : Atomic 3 := fun x _ _ =>
  let b := (x 1).getD false
  let c := (x 0).getD false || b
  (![.pop,.pop,.push b,.push c], .queryBit c)

def scan := loop (nonempty 1) (atom scanOne)
def submit := atom (k := 3) (fun _ _ _ => (idle 3,.submit))
def putBack : Atomic 3 := fun x yes _ =>
  (![.keep,.push ((if yes then x 3 else x 2).getD false),.pop,.pop],.wait)
def restore := loop (nonempty 2) (atom putBack)
def round := seqBlock scan (seqBlock submit restore)
def passes := loop (nonempty 0) round

def sendBit : Atomic 3 := fun x _ _ =>
  (![.keep,.pop,.keep,.keep],.emit ((x 1).getD false))
def send := loop (nonempty 1) (atom sendBit)
def greedy := seqBlock passes send

lemma store_eq {s t : Store 3} (h : ∀ i, s.regs i = t.regs i)
    (hp : s.pending = t.pending) (hr : s.reply = t.reply) (ho : s.output = t.output) :
    s = t := by
  cases s; cases t; congr; exact funext h

variable (O : Oracle)

lemma scan_one (i j : Bool) (x y u v p : Bits) (b : Bool) :
    Exec (atom scanOne) O (four (i::x) (j::y) u v p b)
      (four x y (j::u) ((i || j)::v) ((i || j)::p) b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro l; fin_cases l <;> rfl

lemma scan_all (x y : Bits) (h : x.length = y.length) (tail u v p : Bits) (b : Bool) :
    Iter (nonempty 1) (atom scanOne) O (four (x++tail) y u v p b)
      (four tail [] (y.reverse++u) ((takeOr x y).reverse++v)
        ((takeOr x y).reverse++p) b) (2*y.length+1) := by
  induction y generalizing x u v p with
  | nil =>
    cases x with
    | nil => exact .stop (fun _ => rfl)
    | cons => simp at h
  | cons j y ih =>
    cases x with
    | nil => simp at h
    | cons i x =>
      have h' := ih x (by simpa using h) (j::u) ((i||j)::v) ((i||j)::p)
      have s := Iter.step (g := nonempty 1) (fun _ => rfl)
        (scan_one O i j (x++tail) y u v p b) h'
      simpa [takeOr,show 1+(2*y.length+1)+1 = 2*(y.length+1)+1 by omega] using s

lemma ask_row (x u v w : Bits) (b : Bool) :
    Exec submit O (four x [] u v w.reverse b) (four x [] u v [] (O w)) 1 := by
  apply exec_atom
  intro r
  simp [four,update,ports,idle,edit]

lemma restore_one (i j : Bool) (x y u v : Bits) (b : Bool) :
    Exec (atom putBack) O (four x y (i::u) (j::v) [] b)
      (four x ((if b then j else i)::y) u v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro l; fin_cases l <;> cases b <;> rfl

lemma restore_all (u v : Bits) (h : u.length = v.length) (x y : Bits) (b : Bool) :
    Iter (nonempty 2) (atom putBack) O (four x y u v [] b)
      (four x ((if b then v else u).reverse++y) [] [] [] b) (2*u.length+1) := by
  induction u generalizing v y with
  | nil =>
    cases v with
    | nil => cases b <;> exact .stop (fun _ => rfl)
    | cons => simp at h
  | cons i u ih =>
    cases v with
    | nil => simp at h
    | cons j v =>
      have h' := ih v (by simpa using h) ((if b then j else i)::y)
      have s := Iter.step (g := nonempty 2) (fun _ => rfl)
        (restore_one O i j x y u v b) h'
      cases b <;> simpa [show 1+(2*u.length+1)+1 = 2*(u.length+1)+1 by omega] using s

lemma process (x y : Bits) (h : x.length = y.length) (tail : Bits) (b : Bool) :
    let w := takeOr x y
    Exec round O (four (x++tail) y [] [] [] b)
      (four tail (if O w then w else y) [] [] [] (O w)) (4*y.length + 3) := by
  intro w
  have hw : w.length = y.length := by simp [w,takeOr,h]
  have s := (scan_all O x y h tail [] [] [] b).exec
  simp only [List.append_nil] at s
  have t := (restore_all O y.reverse w.reverse (by simp [hw]) tail [] (O w)).exec
  have e : (if O w then w.reverse else y.reverse).reverse = if O w then w else y := by
    split <;> simp
  rw [e,List.append_nil,List.length_reverse] at t
  rw [show 4*y.length+3 = (2*y.length+1) + (1 + (2*y.length+1)) by omega]
  exact s.then_do ((ask_row O tail y.reverse w.reverse w b).then_do t)

lemma send_all (x out : Bits) (b : Bool) :
    Iter (nonempty 1) (atom sendBit) O (four [] x [] [] [] b out)
      (four [] [] [] [] [] b (x.reverse++out)) (2*x.length+1) := by
  induction x generalizing out with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    have e : Exec (atom sendBit) O (four [] (i::x) [] [] [] b out)
        (four [] x [] [] [] b (i::out)) 1 := by
      apply exec_atom
      intro r
      refine store_eq ?_ rfl rfl rfl
      intro l; fin_cases l <;> rfl
    have s := Iter.step (g := nonempty 1) (fun _ => rfl) e (ih (i::out))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using s

end Pass
end
end BasisSampling.Program
