import GridRoll

/-! A continuation proof for a program that reads a fresh bit in
each coordinate whenever it has not yet resolved the decision tree.
The loop may run forever on particular bit sequences. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
variable {n k : ℕ} {α Q R : Type} {z : Test} {O : Oracle} {P : Block 3 Q} {U : Block 3 R}
variable [Fintype α] {m d : ℕ} {a : ℝ} {t : Plan n α} {L : Layout n}
    {out : α → Store 3 → Prop} {g : α → ℝ} {C : Entry 3}

def atTest (t : Plan n α) (L : Layout n) (z : Test) (m d : ℕ) (a : ℝ)
    (g : α → ℝ) : Entry 3 := fun u c =>
  ∃ (k : ℕ) (i : Prefix n k), t.probe i = none ∧ u = L.live i ∧
    c = t.account m d (a*fee z) g k i

def waitTest (t : Plan n α) (L : Layout n) (z : Test) (m d : ℕ) (a : ℝ)
    (g : α → ℝ) (C : Entry 3) : Entry 3 := fun u c =>
  (∃ h, atTest t L z m d a g u h ∧ c = 2*fee z+h) ∨ result z C u c

lemma balance_nn (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w) (i : Prefix n k) :
    0 ≤ t.account m d (a*fee z) g k i :=
  add_nonneg (mul_nonneg (mul_nonneg ha (fee_nonneg z)) (t.future_nn m d i))
    (t.payoff_nn g hg i)

lemma close_prefix (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w u, out w u → C u (g w)) {u : Store 3} {i : Prefix n k}
    (hu : Ended t L out k i u) :
    ∃ c, waitTest t L z m d a g C u c ∧ 0 ≤ c ∧
      c ≤ 2*fee z + t.account m d (a*fee z) g k i := by
  have hf := fee_nonneg z
  unfold Ended at hu
  cases h : t.probe i with
  | none =>
    rw [h] at hu
    exact ⟨_,Or.inl ⟨_,⟨k,i,h,hu,rfl⟩,rfl⟩,
      add_nonneg (by positivity) (balance_nn ha hg i),le_rfl⟩
  | some w =>
    rw [h] at hu
    exact ⟨_,Or.inr ⟨hu.1,g w,hc w u hu.2,hg w,rfl⟩,
      add_nonneg (by positivity) (hg w),
      add_le_add_right (t.account_done m d (mul_nonneg ha hf) g i w h) _⟩

lemma refresh (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w u, out w u → C u (g w))
    (h : Refinement P O t L out m d a) :
    Flow (seqBlock roll P) O z (atTest t L z m d a g) (waitTest t L z m d a g C) := by
  apply Flow.collect
  rintro _ _ ⟨k,i,hi,rfl,rfl⟩
  let W := waitTest t L z m d a g C
  let next (r : Grid n 2) := t.account m d (a*fee z) g (k+1) (child i r)
  let F (r : Grid n 2) := (a*stagePrice m d k - rollCost n)*fee z + next r
  have hf := fee_nonneg z
  have hroom : 0 ≤ a*stagePrice m d k - rollCost n := by
    obtain ⟨_,s,_,_,hs⟩ := h k i hi ⟨0,Nat.two_pow_pos _⟩
    linarith
  have hF (r) : 0 ≤ F r := add_nonneg (mul_nonneg hroom hf)
    (balance_nn ha hg (k:=k+1) (child i r))
  have he (j : Fin (2^n)) : Flow P O z (point (L.read i j) (F (L.digits j))) W := by
    obtain ⟨u,s,hP,hu,hs⟩ := h k i hi j
    obtain ⟨c,hc',hn,hb⟩ := close_prefix (m:=m) (d:=d) (z:=z) ha hg hc hu
    apply (hP.post hn hc').increase
    unfold F next
    linarith only [hb,mul_le_mul_of_nonneg_right hs hf]
  have hr := roll_grid L.digits (L.payload k i) (L.reply k i) W F hF he
  refine hr.increase ?_
  rw [t.account_split m d _ _ i hi,show mean F =
    (a*stagePrice m d k - rollCost n)*fee z + mean next from mean_plus (by decide) _ _]
  unfold next
  apply le_of_eq
  ring

end Stream
end
end BasisSampling.Program
