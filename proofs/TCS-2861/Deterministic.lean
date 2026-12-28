import Control

/-! Exact costs for deterministic subroutines, used inside arbitrary
randomized programs. Input-specific accounts can be combined by taking
their union at every control state. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {k : ℕ} {Q R : Type} {z : Test} {O : Oracle}
  {P : Block k Q} {T : Block k R} {A B C : Entry k}

def point (a : Store k) (t : ℝ) : Entry k := fun b u => a = b ∧ t = u

lemma Flow.collect (h : ∀ a c, A a c → Flow P O z (point a c) B) : Flow P O z A B := by
  let Good (J : Account k Q) := ∀ q a c, J q a c → Pay O z (exitTo J B) (P.step q) a c
  let K : Account k Q := fun q a c => ∃ J : Account k Q, Good J ∧ J q a c
  refine ⟨K,?_,?_⟩
  · intro a c ha
    obtain ⟨J,g,hJ⟩ := h a c ha
    exact ⟨J,hJ,g a c ⟨rfl,rfl⟩⟩
  · rintro q a c ⟨J,hJ,hj⟩
    obtain ⟨hn,v,hv,hp⟩ := hJ q a c hj
    refine ⟨hn,v,?_,hp⟩
    intro b
    specialize hv b
    unfold after at hv ⊢
    cases he : (P.step q (view a) a.reply b).1 <;> rw [he] at hv
    · exact hv
    · exact ⟨J,hJ,hv⟩

lemma Flow.atPoint {a : Store k} {t : ℝ} (h : Flow P O z A B) (ha : A a t) :
    Flow P O z (point a t) B := by
  refine h.weaken ?_ (fun _ _ h => h)
  rintro _ _ ⟨rfl,rfl⟩
  exact ha

def Exec (P : Block k Q) (O : Oracle) (a b : Store k) (t : ℕ) :=
  ∀ (z : Test) (c : ℝ), 0 ≤ c →
    Flow P O z (point a (2 * t * fee z + c)) (point b c)

variable {a b d : Store k} {t u : ℕ}

lemma Exec.then_do (h : Exec P O a b t) (h' : Exec T O b d u) :
    Exec (seqBlock P T) O a d (t+u) := by
  intro z c hc
  have hn := fee_nonneg z
  rw [show 2 * ((↑(t+u) : ℝ)) * fee z + c =
      2 * t * fee z + (2 * u * fee z + c) by push_cast; ring]
  exact (h z _ (by positivity)).seq (h' z c hc)

lemma Exec.post (h : Exec P O a b t) {c : ℝ} (hc : 0 ≤ c) (hb : B b c) :
    Flow P O z (point a (2 * t * fee z + c)) B := by
  refine (h z c hc).weaken (fun _ _ h => h) ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact hb

lemma exec_atom {v : Atomic k}
    (h : ∀ r, let f := v (view a) a.reply r
              update O a f.1 f.2 = b) : Exec (atom v) O a b 1 := by
  intro z c hc
  apply atom_rule
  rintro _ _ ⟨rfl,rfl⟩
  have hn := fee_nonneg z
  exact ⟨by positivity,fun _ => c, fun r => ⟨(h r).symm,rfl⟩,by simp⟩

lemma exec_branch_left {g : Guard k} (hg : ∀ r, g (view a) a.reply r = true)
    (h : Exec P O a b t) : Exec (branch g P T) O a b (t+1) := by
  intro z c hc
  have empty : Flow T O z (fun _ _ => False) (point b c) :=
    ⟨fun _ _ _ => False,fun _ _ h => h,fun _ _ _ h => h.elim⟩
  apply branch_rule (h z c hc) empty
  rintro _ _ ⟨rfl,rfl⟩
  have hn := fee_nonneg z
  refine ⟨by positivity,fun _ => 2 * t * fee z + c,?_,?_⟩
  · intro r
    rw [hg,if_pos rfl]
    exact ⟨rfl,rfl⟩
  · push_cast
    exact le_of_eq (by ring)

lemma exec_branch_right {g : Guard k} (hg : ∀ r, g (view a) a.reply r = false)
    (h : Exec T O a b t) : Exec (branch g P T) O a b (t+1) := by
  intro z c hc
  have empty : Flow P O z (fun _ _ => False) (point b c) :=
    ⟨fun _ _ _ => False,fun _ _ h => h,fun _ _ _ h => h.elim⟩
  apply branch_rule empty (h z c hc)
  rintro _ _ ⟨rfl,rfl⟩
  have hn := fee_nonneg z
  refine ⟨by positivity,fun _ => 2 * t * fee z + c,?_,?_⟩
  · intro r
    rw [hg,if_neg (by decide : false ≠ true)]
    exact ⟨rfl,rfl⟩
  · push_cast
    exact le_of_eq (by ring)

inductive Iter (g : Guard k) (P : Block k Q) (O : Oracle) : Store k → Store k → ℕ → Prop
  | stop {a : Store k} (h : ∀ r, g (view a) a.reply r = false) : Iter g P O a a 1
  | step {a b d : Store k} {t u : ℕ} (hg : ∀ r, g (view a) a.reply r = true) (h : Exec P O a b t)
      (rest : Iter g P O b d u) : Iter g P O a d (t+u+1)

lemma Iter.exec {g : Guard k} (h : Iter g P O a d t) : Exec (loop g P) O a d t := by
  intro z c hc
  let cost (n : ℕ) := 2 * (n:ℝ) * fee z + c
  have hn := fee_nonneg z
  have hpos (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity
  let A : Entry k := fun a t => ∃ u, Iter g P O a d u ∧ cost u = t
  let B : Entry k := fun a t => ∃ v u b, Exec P O a b v ∧ Iter g P O b d u ∧ cost (v+u) = t
  have hb : Flow P O z B A := by
    apply Flow.collect
    rintro a _ ⟨v,u,b,hv,hu,rfl⟩
    rw [show cost (v+u) = 2 * v * fee z + cost u by unfold cost; push_cast; ring]
    exact hv.post (hpos u) ⟨u,hu,rfl⟩
  have ht : Flow (loop g P) O z A (point d c) := by
    apply loop_rule hb
    rintro a _ ⟨n,hiter,rfl⟩
    refine ⟨hpos n,?_⟩
    cases hiter with
    | stop e =>
      refine ⟨fun _ => c,?_,?_⟩
      · intro r
        rw [e,if_neg (by decide : false ≠ true)]
        exact ⟨rfl,rfl⟩
      · simp [cost]
    | @step a b _ i j e hv hu =>
      refine ⟨fun _ => cost (i+j),?_,?_⟩
      · intro r
        rw [e,if_pos rfl]
        exact ⟨i,j,b,hv,hu,rfl⟩
      · unfold cost
        push_cast
        exact le_of_eq (by ring)
  exact ht.atPoint ⟨t,h,rfl⟩

end
end BasisSampling.Program
