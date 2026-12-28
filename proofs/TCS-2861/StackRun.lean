import StackCode

/-! A controller instruction is simulated by two actual transitions.
The second transition only writes to stacks and ignores the random bit. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q : Type} [Fintype Q] {P : Controller k Q}

structure Rel (P : Controller k Q) (s : OState (compile P)) (q : Q) (a : Store k) : Prop where
  pc : readTag P s.q = .inl q
  tapes : ∀ i : Reg k, represents (s.tape i) (s.heads i) (a.regs i)
  pending : s.pending = a.pending
  reply : s.reply = a.reply
  output : s.output = a.output

lemma initial (P : Controller k Q) (x : Bits) :
    Rel P (oStart (compile P) x) P.start (init k x) := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · rfl
  · intro i j
    by_cases hi : i = 0
    · subst i
      simp [oStart,init]
      cases x[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    · simp [oStart,init,hi,mark]
      rw [if_neg (fun h => hi h.1)]
      rfl

variable {s : OState (compile P)} {q : Q} {a : Store k}

lemma Rel.peek_eq (h : Rel P s q a) :
    (fun i => peek (snapshot s i)) = view a :=
  funext fun i => tape_top (h.tapes i)

lemma Rel.stop (h : Rel P s q a) (O : Oracle) (b : Bool)
    (e : P.step q (view a) a.reply b = none) :
    tick O s b = none := by
  unfold tick
  simp only [compile,h.pc,h.reply]
  rw [← h.peek_eq] at e
  erw [e]

def middle (s : OState (compile P)) (r : Q) (d : Action k) (v : Store k) :
    OState (compile P) :=
  ⟨tag (.inr (r,d)),s.tape,fun i => shift (s.heads i) (dir (d i)),
    v.pending,v.reply,v.output⟩

def finish (s : OState (compile P)) (r : Q) (d : Action k) : OState (compile P) :=
  ⟨tag (.inl r),fun i => Function.update (s.tape i) (s.heads i) (write (d i) (snapshot s i)),
    s.heads,s.pending,s.reply,s.output⟩

lemma Rel.advance (h : Rel P s q a) (O : Oracle) (b : Bool)
    {r : Q} {d : Action k} {op : Port}
    (e : P.step q (view a) a.reply b = some (r,d,op)) :
    tick O s b = some (middle s r d (update O a d op)) := by
  unfold tick
  simp only [compile,h.pc,h.reply]
  rw [← h.peek_eq] at e
  erw [e]
  cases op <;> simp [middle,update,ports,putPort,snapshot,h.pending,h.output] <;> rfl

lemma second (O : Oracle) (s : OState (compile P)) (r : Q) (d : Action k)
    (v : Store k) (b : Bool) :
    tick O (middle s r d v) b = some (finish (middle s r d v) r d) := by
  simp [tick,compile,middle,tag_ok,putPort,finish,shift,snapshot]

lemma Rel.next (h : Rel P s q a) (O : Oracle) (r : Q) (d : Action k) (op : Port) :
    let v := update O a d op
    Rel P (finish (middle s r d v) r d) r v := by
  intro v
  refine ⟨tag_ok _ _,?_,rfl,rfl,rfl⟩
  intro i
  cases op <;> exact tape_update (h.tapes i) (d i)

end
end BasisSampling.Program
