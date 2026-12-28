import WordMachine

/-! Framing and basic tape transfers. Each framed bit carries a
leading one. A zero in this position ends the word. Hence even an
empty word can be stacked above another word unambiguously. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def frame : Bits → Bits → Bits
  | [],v => false :: v
  | b::u,v => true :: b :: frame u v

lemma frame_length (u v : Bits) : (frame u v).length = 2*u.length+1+v.length := by
  induction u with
  | nil => simp [frame,Nat.add_comm]
  | cons i u ih =>
    simp only [frame,List.length_cons,ih]
    omega

def moveOut : Atomic 3 := fun x _ _ =>
  (![.push ((x 1).getD false),.pop,.keep,.keep],.wait)
def moveIn : Atomic 3 := fun x _ _ =>
  (![.pop,.push ((x 0).getD false),.keep,.keep],.wait)

variable (D : Oracle) (b : Bool)

lemma move_out (i : Bool) (u y w v : Bits) :
    Exec (atom moveOut) D (four u (i::y) w v [] b) (four (i::u) y w v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma move_in (i : Bool) (u y w v : Bits) :
    Exec (atom moveIn) D (four (i::u) y w v [] b) (four u (i::y) w v [] b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma out_iter (u y w v : Bits) :
    Iter (nonempty 1) (atom moveOut) D (four u y w v [] b)
      (four (y.reverse++u) [] w v [] b) (2*y.length+1) := by
  induction y generalizing u with
  | nil => exact .stop (fun _ => rfl)
  | cons i y ih =>
    have h := Iter.step (g:=nonempty 1) (fun _ => rfl) (move_out D b i u y w v) (ih (i::u))
    simpa [show 1+(2*y.length+1)+1 = 2*(y.length+1)+1 by omega] using h

lemma in_iter (u y w v : Bits) :
    Iter (nonempty 0) (atom moveIn) D (four u y w v [] b)
      (four [] (u.reverse++y) w v [] b) (2*u.length+1) := by
  induction u generalizing y with
  | nil => exact .stop (fun _ => rfl)
  | cons i u ih =>
    have h := Iter.step (g:=nonempty 0) (fun _ => rfl) (move_in D b i u y w v) (ih (i::y))
    simpa [show 1+(2*u.length+1)+1 = 2*(u.length+1)+1 by omega] using h
end
end BasisSampling.Program.Tape
