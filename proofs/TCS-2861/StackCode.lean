import ClockStep

/-! Storage for finite-control programs. One bit stack is realized by
one tape. The head scans the first list cell. Pushing moves left and
overwrites the newly exposed cell during the second phase. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

inductive Edit where
  | keep
  | pop
  | push (b : Bool)
  deriving DecidableEq, Fintype

def edit : Edit → Bits → Bits
  | .keep, l => l
  | .pop, l => l.tail
  | .push b, l => b :: l

def dir : Edit → Motion
  | .keep => .stay
  | .pop => .right
  | .push _ => .left

def mark : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def peek (b : Fin 3) : Option Bool :=
  if b = 0 then none else some (b = 2)

@[simp] lemma peek_mark (o : Option Bool) : peek (mark o) = o := by
  rcases o with _|(_|_) <;> decide

def write : Edit → Fin 3 → Fin 3
  | .push b, _ => mark (some b)
  | _, a => a

def represents (t : ℤ → Fin 3) (z : ℤ) (l : Bits) : Prop :=
  ∀ k : ℕ, t (z + k) = mark l[k]?

lemma tape_top {t : ℤ → Fin 3} {z : ℤ} {l : Bits} (h : represents t z l) :
    peek (t z) = l.head? := by
  have e := h 0
  simp at e
  rw [e, peek_mark]
  cases l <;> rfl

lemma tape_update {t : ℤ → Fin 3} {z : ℤ} {l : Bits} (h : represents t z l) (d : Edit) :
    let a := shift z (dir d)
    represents (Function.update t a (write d (t a))) a (edit d l) := by
  intro a k
  cases d with
  | keep => simpa [a,dir,edit,write,shift] using h k
  | pop =>
    have e : z + 1 + (k:ℤ) = z + ((k+1:ℕ):ℤ) := by omega
    dsimp [a,dir,edit,write,shift]
    rw [Function.update_eq_self, e,h]
    cases l <;> simp
  | push b =>
    cases k with
    | zero => simp [a,dir,shift,write,edit]
    | succ k =>
      have e : z - 1 + ((k:ℤ)+1) = z + k := by omega
      dsimp [a,dir,shift,write,edit]
      rw [e,Function.update_of_ne (by omega : z+(k:ℤ) ≠ z-1),h]

abbrev Reg (k : ℕ) := Fin (k+1)
abbrev Stacks (k : ℕ) := Reg k → Bits
abbrev Action (k : ℕ) := Reg k → Edit
abbrev View (k : ℕ) := Reg k → Option Bool

structure Store (k : ℕ) where
  regs : Stacks k
  pending : Bits
  reply : Bool
  output : Bits

variable {k : ℕ}
def init (k : ℕ) (x : Bits) : Store k :=
  ⟨fun i => if i = 0 then x else [], [], false, []⟩

def ports (O : Oracle) (s : Store k) : Port → Store k
  | .wait => s
  | .emit b => {s with output := b :: s.output}
  | .queryBit b => {s with pending := b :: s.pending}
  | .submit => {s with pending := [],reply := O s.pending.reverse}

def update (O : Oracle) (s : Store k) (d : Action k) (op : Port) : Store k :=
  ports O {s with regs := fun i => edit (d i) (s.regs i)} op

def view (s : Store k) : View k := fun i => (s.regs i).head?

structure Controller (k : ℕ) (Q : Type) where
  start : Q
  step : Q → View k → Bool → Bool → Option (Q × Action k × Port)

abbrev Phase (k : ℕ) (Q : Type) := Q ⊕ (Q × Action k)
abbrev Labels (k : ℕ) (Q : Type) [Fintype Q] := Fin (Fintype.card (Phase k Q)+1)

variable {Q : Type} [Fintype Q]

def tag (s : Phase k Q) : Labels k Q := (Fintype.equivFin _ s).succ

def readTag (P : Controller k Q) (i : Labels k Q) : Phase k Q :=
  Fin.cases (.inl P.start) (fun j => (Fintype.equivFin _).symm j) i

@[simp] lemma tag_ok (P : Controller k Q) (s : Phase k Q) : readTag P (tag s) = s := by
  simp [readTag,tag]

def compile (P : Controller k Q) : OracleTM where
  states := Fintype.card (Phase k Q)
  tapes := k
  alphabet := 0
  step pc x reply b :=
    match readTag P pc with
    | .inl q =>
      match P.step q (fun i => peek (x i)) reply b with
      | none => none
      | some (r,d,op) => some (tag (.inr (r,d)), x,fun i => dir (d i),op)
    | .inr (r,d) =>
      some (tag (.inl r),fun i => write (d i) (x i),fun _ => .stay,.wait)

end
end BasisSampling.Program
