import StackRun
/-! An upper bound, uniform over finite clocks. A state can have more
than one valid bound, so a proof can retain arbitrary history as ghost data.
No almost-sure termination assumption enters the clock induction. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q : Type} [Fintype Q] {P : Controller k Q} {z : Test} {O : Oracle}

abbrev Account (k : ℕ) (Q : Type) := Q → Store k → ℝ → Prop

inductive Charge (P : Controller k Q) (O : Oracle) (z : Test)
    (J : Account k Q) (q : Q) (a : Store k) (c : ℝ) : Prop
  | halt (stop : ∀ b, P.step q (view a) a.reply b = none)
      (paid : fee z + prize a.output.reverse z ≤ c)
  | step (r : Bool → Q) (d : Bool → Action k) (op : Bool → Port) (v : Bool → ℝ)
      (advance : ∀ b, P.step q (view a) a.reply b = some (r b,d b,op b))
      (post : ∀ b, J (r b) (update O a (d b) (op b)) (v b))
      (paid : 2 * fee z + (v true + v false) / 2 ≤ c)

def Valid (P : Controller k Q) (O : Oracle) (z : Test) (J : Account k Q) : Prop :=
  ∀ q a c, J q a c → 0 ≤ c ∧ Charge P O z J q a c

lemma fee_nonneg (z : Test) : 0 ≤ fee z := by cases z <;> simp [fee]

theorem clock_le {J : Account k Q} (h : Valid P O z J) (t : ℕ)
    {s : OState (compile P)} {q : Q} {a : Store k} {c : ℝ}
    (hs : Rel P s q a) (hj : J q a c) :
    val O s t z ≤ c := by
  induction t using Nat.strong_induction_on generalizing s q a c with
  | h t ih =>
    obtain ⟨hc,chg⟩ := h q a c hj
    cases t with
    | zero => simpa only [val_zero] using hc
    | succ t =>
      cases chg with
      | halt stop paid =>
        rw [val_halt (fun b => hs.stop O b (stop b)),hs.output]
        exact paid
      | step r d op v adv post paid =>
        let w b := update O a (d b) (op b)
        let m b := middle s (r b) (d b) (w b)
        have hm : ∀ b, tick O s b = some (m b) := fun b => hs.advance O b (adv b)
        have ht (b : Bool) : val O (m b) t z ≤ fee z + v b := by
          cases t with
          | zero =>
            rw [val_zero]
            exact add_nonneg (fee_nonneg z) (h _ _ _ (post b)).1
          | succ t =>
            let u := finish (m b) (r b) (d b)
            have hu : ∀ b', tick O (m b) b' = some u := second O s (r b) (d b) (w b)
            rw [val_step hu,add_self_div_two]
            exact add_le_add_right
              (ih t (by omega) (hs.next O (r b) (d b) (op b)) (post b)) _
        rw [val_step hm]
        linarith only [ht true,ht false,paid]

def Budget (P : Controller k Q) (O : Oracle) (z : Test) (q : Q) (a : Store k) (c : ℝ) :=
  ∃ J : Account k Q, Valid P O z J ∧ J q a c

def target {n : ℕ} (price : ℝ) (law : Subsets n → ℝ) : Test → ℝ
  | none => price
  | some y => wordMass law y

theorem compile_correct {x : Bits} {n : ℕ} {price : ℝ} {dist : Subsets n → ℝ}
    (h : ∀ z, Budget P O z P.start (init k x) (target price dist z)) :
    let X := trace O (oStart (compile P) x)
    cost X price ∧ Dominated X dist := by
  constructor
  · intro t
    obtain ⟨J,g,hg⟩ := h none
    exact clock_le g t (initial P x) hg
  · intro t y
    obtain ⟨J,g,hg⟩ := h (some y)
    exact clock_le g t (initial P x) hg

theorem reduce_to_controller (P : Controller k Q) (a b : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
      matroid I → Promised I p →
      ∃ r, MaxChain I p r ∧ ∀ z, Budget P (ask I) z P.start (init k (encode p))
        (target (poly a b (n+(encode p).length)) (output I p r) z)) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_machine (M := compile P) (a := a) (b := b)
  intro n hn I p hm hp
  obtain ⟨r,hr,hb⟩ := h n hn I p hm hp
  obtain ⟨ht,hd⟩ := compile_correct hb
  exact ⟨ht,r,hr,hd⟩

end
end BasisSampling.Program
