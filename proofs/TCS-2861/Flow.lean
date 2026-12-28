import Budget
/-! Compositional verification of finite controllers. Each continuation
may specify different admissible budgets at the same store. Exiting a
block costs nothing beyond the transition that enters its continuation. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q R : Type} {z : Test} {O : Oracle}

abbrev Entry (k : ℕ) := Store k → ℝ → Prop
abbrev Move (k : ℕ) (Q : Type) := Q × Action k × Port
abbrev Instr (k : ℕ) (Q : Type) := View k → Bool → Bool → Move k Q

structure Block (k : ℕ) (Q : Type) where
  start : Q
  step : Q → Instr k (Option Q)

def jump (f : Q → R) (u : Move k Q) : Move k R := (f u.1, u.2)

def after (O : Oracle) (a : Store k) (J : Account k Q) (u : Move k Q) : ℝ → Prop :=
  J u.1 (update O a u.2.1 u.2.2)

def Pay (O : Oracle) (z : Test) (J : Account k Q) (u : Instr k Q) : Entry k :=
  fun a c => 0 ≤ c ∧ ∃ v : Bool → ℝ,
    (∀ b, after O a J (u (view a) a.reply b) (v b)) ∧
    2 * fee z + (v true + v false) / 2 ≤ c

def wire (f : Q → R) (u : Instr k Q) : Instr k R := fun x y b => jump f (u x y b)

lemma Pay.wire {J : Account k Q} {K : Account k R} {u : Instr k Q} {a : Store k}
    {c : ℝ} (h : Pay O z J u a c) (f : Q → R)
    (g : ∀ q a c, J q a c → K (f q) a c) : Pay O z K (Program.wire f u) a c := by
  obtain ⟨hn,v,hv,hp⟩ := h
  exact ⟨hn,v,fun b => g _ _ _ (hv b),hp⟩

def exitTo (J : Account k Q) (B : Entry k) : Account k (Option Q)
  | none => B
  | some q => J q

def Flow (P : Block k Q) (O : Oracle) (z : Test) (A B : Entry k) : Prop :=
  ∃ J : Account k Q,
    (∀ a c, A a c → J P.start a c) ∧
    ∀ q a c, J q a c → Pay O z (exitTo J B) (P.step q) a c

variable {P : Block k Q} {A B C : Entry k}

def haltAt (z : Test) : Entry k := fun a c => fee z + prize a.output.reverse z ≤ c

def close (P : Block k Q) : Controller k (Option Q) where
  start := some P.start
  step q x y b := q.map fun i => P.step i x y b

lemma prize_nonneg (w : Bits) (z : Test) : 0 ≤ prize w z := by
  cases z with
  | none => exact le_rfl
  | some y => simp [prize]; split <;> norm_num

theorem Flow.close [Fintype Q] (h : Flow P O z A (haltAt z))
    {a : Store k} {c : ℝ} (h₀ : A a c) :
    Budget (Program.close P) O z (some P.start) a c := by
  obtain ⟨J,g,hJ⟩ := h
  refine ⟨exitTo J (haltAt z),?_,g a c h₀⟩
  intro q w t hw
  cases q with
  | none =>
    have ht : fee z + prize w.output.reverse z ≤ t := hw
    exact ⟨le_trans (add_nonneg (fee_nonneg z) (prize_nonneg _ z)) ht,
      .halt (fun _ => rfl) ht⟩
  | some q =>
    obtain ⟨hn,v,hv,hp⟩ := hJ q w t hw
    let u b := P.step q (view w) w.reply b
    exact ⟨hn,.step (fun b => (u b).1) (fun b => (u b).2.1) (fun b => (u b).2.2)
      v (fun _ => rfl) hv hp⟩

theorem Flow.weaken {D : Entry k} (h : Flow P O z A B)
    (hin : ∀ a c, C a c → A a c) (hout : ∀ a c, B a c → D a c) : Flow P O z C D := by
  obtain ⟨J,g,hJ⟩ := h
  refine ⟨J,fun a c hc => g a c (hin a c hc),?_⟩
  intro q a c hj
  obtain ⟨hn,v,hv,hp⟩ := hJ q a c hj
  refine ⟨hn,v,?_,hp⟩
  intro b
  specialize hv b
  unfold after at hv ⊢
  cases he : (P.step q (view a) a.reply b).1 <;> rw [he] at hv
  · exact hout _ _ hv
  · exact hv

def seqBlock (P : Block k Q) (T : Block k R) : Block k (Q ⊕ R) where
  start := .inl P.start
  step
    | .inl q => wire (fun s => some (Option.elim s (.inr T.start) Sum.inl)) (P.step q)
    | .inr r => wire (Option.map Sum.inr) (T.step r)

theorem Flow.seq {T : Block k R} (h : Flow P O z A B) (h' : Flow T O z B C) :
    Flow (seqBlock P T) O z A C := by
  obtain ⟨J,g,hJ⟩ := h
  obtain ⟨K,f,hK⟩ := h'
  refine ⟨Sum.elim J K,g,?_⟩
  rintro (q|r) a c hj
  · apply (hJ q a c hj).wire
    rintro (_|q') w t hw
    · exact f w t hw
    · exact hw
  · apply (hK r a c hj).wire
    rintro (_|r') w t hw <;> exact hw

end
end BasisSampling.Program
