import OrderCorrection
/-! Flip coins until the first failure or exhaustion of a unary counter.
The counter is then cleared in either branch. No source of randomness
other than the single fair bit of an official transition is used. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Pass Walk

def pop : Atomic 3 := fun _ _ _ => (![.pop,.keep,.keep,.keep],.wait)
def trial : Guard 3 := fun x _ b => (x 0).isSome && b
def clear := loop (nonempty 0) (atom pop)
def toss := loop trial (atom pop)

def select {Q R : Type} (P : Block 3 Q) (T : Block 3 R) :=
  seqBlock toss (branch (nonempty 0) (seqBlock clear P) (seqBlock clear T))

variable {O : Oracle} {z : Test} {A : Entry 3} {Q R : Type}
  {P : Block 3 Q} {T : Block 3 R} {c d : ℝ}

def buffer (y : Bits) (b : Bool) (x : Bits) := four x y [] [] [] b

lemma remove (y : Bits) (b i : Bool) (x : Bits) :
    Exec (atom pop) O (buffer y b (i::x)) (buffer y b x) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro l; fin_cases l <;> rfl

lemma clear_exec (y : Bits) (b : Bool) (x : Bits) :
    Exec clear O (buffer y b x) (buffer y b []) (2*x.length+1) := by
  apply Iter.exec
  induction x with
  | nil => exact .stop (fun _ => rfl)
  | cons i x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+(2*x.length+1)+1 by omega]
    exact .step (fun _ => rfl) (remove y b i x) ih

def mix (q : ℕ) (c d : ℝ) := (1-dyad q)*c + dyad q*d

def due (z : Test) (c d : ℝ) (q : ℕ) :=
  2 * (2*(q:ℝ)+3) * fee z + mix q c d

def tailPay (z : Test) (c d : ℝ) (x : Bits) :=
  2 * (2*(x.length:ℝ)+2) * fee z + if x.isEmpty then d else c

lemma due_nn (hc : 0 ≤ c) (hd : 0 ≤ d) (q : ℕ) : 0 ≤ due z c d q := by
  have hf := fee_nonneg z
  have hp := dyad_pos q
  have hm := sub_nonneg.mpr (dyad_le q)
  unfold due mix
  positivity

lemma recur (z : Test) (c d : ℝ) (i : Bool) (x : Bits) :
    2 * fee z + (2 * fee z + due z c d x.length + tailPay z c d (i::x))/2 =
      due z c d (i::x).length := by
  simp [due,tailPay,mix,dyad,pow_succ]
  ring

def afterCoins (z : Test) (c d : ℝ) (y : Bits) (b : Bool) : Entry 3 :=
  fun a t => ∃ x, a = buffer y b x ∧ t = tailPay z c d x

lemma toss_rule (hc : 0 ≤ c) (hd : 0 ≤ d) (y : Bits) (b : Bool) (x : Bits) :
    Flow toss O z (point (buffer y b x) (due z c d x.length)) (afterCoins z c d y b) := by
  let J : Entry 3 := fun a t => ∃ x, a = buffer y b x ∧ t = due z c d x.length
  let K : Entry 3 := fun a t => ∃ i x,
    a = buffer y b (i::x) ∧ t = 2*fee z + due z c d x.length
  have body : Flow (atom pop) O z K J := by
    apply Flow.collect
    rintro _ _ ⟨i,x,rfl,rfl⟩
    have e := (remove (O:=O) y b i x).post (z:=z) (B:=J) (due_nn hc hd x.length)
      ⟨x,rfl,rfl⟩
    simpa using e
  have hh : Flow toss O z J (afterCoins z c d y b) := by
    apply loop_rule body
    rintro _ _ ⟨w,rfl,rfl⟩
    refine ⟨due_nn hc hd _,?_⟩
    cases w with
    | nil =>
      refine ⟨fun _ => tailPay z c d [],fun _ => ?_,?_⟩
      · exact ⟨[],rfl,rfl⟩
      · simp [tailPay,due,mix,dyad]
        exact le_of_eq (by ring)
    | cons i w =>
      refine ⟨fun r => if r then 2*fee z + due z c d w.length else tailPay z c d (i::w),
        ?_,(recur z c d i w).le⟩
      intro r
      cases r with
      | false => exact ⟨i::w,rfl,rfl⟩
      | true => exact ⟨i,w,rfl,rfl⟩
  exact hh.atPoint ⟨x,rfl,rfl⟩

lemma tail_rule {y : Bits} {b : Bool} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Flow P O z (point (buffer y b []) c) A)
    (g : Flow T O z (point (buffer y b []) d) A) :
    Flow (branch (nonempty 0) (seqBlock clear P) (seqBlock clear T))
      O z (afterCoins z c d y b) A := by
  let J (e : ℝ) : Entry 3 := fun a t => ∃ x, a = buffer y b x ∧
    t = 2 * (↑(2*x.length+1:ℕ) : ℝ) * fee z + e
  have hh (e : ℝ) (he : 0 ≤ e) :
      Flow clear O z (J e) (point (buffer y b []) e) := by
    apply Flow.collect
    rintro _ _ ⟨x,rfl,rfl⟩
    exact clear_exec y b x z e he
  apply branch_rule ((hh c hc).seq h) ((hh d hd).seq g)
  rintro _ _ ⟨x,rfl,rfl⟩
  have ht := fee_nonneg z
  refine ⟨?_,fun _ => 2 * (↑(2*x.length+1:ℕ) : ℝ) * fee z + if x.isEmpty then d else c,?_,?_⟩
  · unfold tailPay
    split <;> positivity
  · intro r
    cases x with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons i w => exact ⟨i::w,rfl,rfl⟩
  · unfold tailPay
    push_cast
    exact le_of_eq (by ring)

theorem select_rule {y : Bits} {b : Bool} (x : Bits) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : Flow P O z (point (buffer y b []) c) A)
    (g : Flow T O z (point (buffer y b []) d) A) :
    Flow (select P T) O z (point (buffer y b x) (due z c d x.length)) A :=
  (toss_rule hc hd y b x).seq (tail_rule hc hd h g)

end Rare
end
end BasisSampling.Program
