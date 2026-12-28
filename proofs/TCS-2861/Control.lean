import Flow

/-! Primitive instructions, loops and case splits. The loop rule is
valid even when arbitrarily long runs have positive probability. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q R : Type} {z : Test} {O : Oracle} {A B C : Entry k}

abbrev Guard (k : ℕ) := View k → Bool → Bool → Bool
abbrev Atomic (k : ℕ) := View k → Bool → Bool → Action k × Port

def idle (k : ℕ) : Action k := fun _ => .keep

@[simp] lemma update_idle (O : Oracle) (a : Store k) : update O a (idle k) .wait = a := rfl

def atom (u : Atomic k) : Block k Unit :=
  ⟨(), fun _ x y b => (none,u x y b)⟩

lemma atom_rule (u : Atomic k) (h : ∀ a c, A a c → 0 ≤ c ∧ ∃ v : Bool → ℝ,
    (∀ b, let p := u (view a) a.reply b
          B (update O a p.1 p.2) (v b)) ∧ 2 * fee z + (v true + v false) / 2 ≤ c) :
    Flow (atom u) O z A B := ⟨fun _ => A,fun _ _ h => h,fun _ => h⟩

def loop (g : Guard k) (P : Block k Q) : Block k (Option Q) where
  start := none
  step
    | none => fun x y b => (if g x y b then some (some P.start) else none,idle k,.wait)
    | some q => wire some (P.step q)

theorem loop_rule {g : Guard k} {P : Block k Q}
    (h : Flow P O z B A)
    (test : ∀ a c, A a c → 0 ≤ c ∧ ∃ v : Bool → ℝ,
      (∀ b, if g (view a) a.reply b then B a (v b) else C a (v b)) ∧
        2 * fee z + (v true + v false) / 2 ≤ c) :
    Flow (loop g P) O z A C := by
  obtain ⟨J,f,hJ⟩ := h
  refine ⟨exitTo J A,fun _ _ h => h,?_⟩
  rintro (_|q) a c ha
  · obtain ⟨hn,v,hv,hp⟩ := test a c ha
    refine ⟨hn,v,?_,hp⟩
    intro b
    specialize hv b
    change exitTo (exitTo J A) C (if g (view a) a.reply b then some (some P.start) else none)
      a (v b)
    cases e₀ : g (view a) a.reply b <;> simp only [e₀, Bool.false_eq_true, if_false, if_true] at hv ⊢
    · exact hv
    · exact f a _ hv
  · apply (hJ q a c ha).wire
    rintro (_|r) w t hw <;> exact hw

def branch (g : Guard k) (P : Block k Q) (T : Block k R) : Block k (Option (Q ⊕ R)) where
  start := none
  step
    | none => fun x y b =>
      (some (some (if g x y b then Sum.inl P.start else Sum.inr T.start)),idle k,.wait)
    | some (.inl q) => wire (Option.map (some ∘ Sum.inl)) (P.step q)
    | some (.inr r) => wire (Option.map (some ∘ Sum.inr)) (T.step r)

theorem branch_rule {g : Guard k} {P : Block k Q} {T : Block k R} {D : Entry k}
    (h : Flow P O z B D) (h' : Flow T O z C D)
    (test : ∀ a c, A a c → 0 ≤ c ∧ ∃ v : Bool → ℝ,
      (∀ b, if g (view a) a.reply b then B a (v b) else C a (v b)) ∧
        2 * fee z + (v true + v false) / 2 ≤ c) :
    Flow (branch g P T) O z A D := by
  obtain ⟨J,f,hJ⟩ := h
  obtain ⟨K,e,hK⟩ := h'
  refine ⟨exitTo (Sum.elim J K) A,fun _ _ h => h,?_⟩
  rintro (_|q|r) a c ha
  · obtain ⟨hn,v,hv,hp⟩ := test a c ha
    refine ⟨hn,v,?_,hp⟩
    intro b
    specialize hv b
    change Sum.elim J K (if g (view a) a.reply b then .inl P.start else .inr T.start) a (v b)
    cases e₀ : g (view a) a.reply b <;> simp only [e₀, Bool.false_eq_true, if_false, if_true] at hv ⊢
    · exact e _ _ hv
    · exact f _ _ hv
  · apply (hJ q a c ha).wire
    rintro (_|q') w t hw <;> exact hw
  · apply (hK r a c ha).wire
    rintro (_|r') w t hw <;> exact hw

end
end BasisSampling.Program
