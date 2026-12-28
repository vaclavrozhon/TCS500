import UniformBits

/-! Exact rejection with a continuation depending on the accepted code.
The number of useful codes, W, can equal the full range. The loop bound
also covers a one-point distribution generated with zero random bits. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Pass

def drawCost (k d : ℕ) : ℝ := 2*(2+2*(2*(k:ℝ)+1)+2*d)+2
def due (z : Test) (k d : ℕ) (e : ℝ) := drawCost k d * fee z + e
def tailCost (z : Test) (k d W : ℕ) (e : ℝ) (g : ℕ → ℝ) (i : ℕ) :=
  2*d*fee z + if i<W then 2*fee z + g i else due z k d e

lemma due_nn (z : Test) (k d : ℕ) {e : ℝ} (he : 0 ≤ e) : 0 ≤ due z k d e := by
  have := fee_nonneg z
  unfold due drawCost
  positivity

lemma split_sum {W N : ℕ} (h : W ≤ N) (a b : ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, if i<W then a+g i else b)
      = W*a + (∑ i ∈ range W, g i) + ((N:ℝ)-W)*b := by
  conv_lhs => arg 1; rw [←Nat.add_sub_of_le h]
  rw [sum_range_add]
  have h₁ : ∀ i ∈ range W, (if i<W then a+g i else b) = a+g i :=
    fun i hi => if_pos (mem_range.mp hi)
  rw [sum_congr rfl h₁,sum_add_distrib]
  simp [Nat.cast_sub h]

lemma pay_trial (z : Test) (k d W : ℕ) (g : ℕ → ℝ) (e : ℝ)
    (lo : W ≤ 2^k) (hi : 2^k ≤ 2*W)
    (hs : ∑ i ∈ range W, g i = W*e) :
    2*fee z + price z k (tailCost z k d W e g) ≤ due z k d e := by
  unfold price tailCost
  rw [sum_add_distrib,split_sum lo,hs,sum_const,card_range,nsmul_eq_mul]
  push_cast
  rw [←add_assoc,← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have he : (2:ℝ)^k ≤ 2*W := by exact_mod_cast hi
  have hu : 0 ≤ (2+2*(2*(k:ℝ)+1)+2*d)*fee z := by
    have := fee_nonneg z
    positivity
  unfold due drawCost
  linarith only [mul_le_mul_of_nonneg_right he hu]

def reject {Q : Type} (P : Block 3 Q) := loop (nonempty 3) (seqBlock roll P)

variable {Q : Type} {P : Block 3 Q} {O : Oracle} {z : Test} {y : Bits} {b : Bool}
    {k d W : ℕ} {e : ℝ} {g : ℕ → ℝ} {C : Entry 3}

def result (z : Test) (C : Entry 3) (a : Store 3) (c : ℝ) :=
  a.regs 3 = [] ∧ ∃ t, C a t ∧ 0 ≤ t ∧ c = 2*fee z+t

def waiting (z : Test) (C : Entry 3) (y : Bits) (b : Bool) (k d : ℕ) (e : ℝ) : Entry 3 :=
  fun a c => point (state y b k []) (due z k d e) a c ∨ result z C a c

def decodeSpec (P : Block 3 Q) (O : Oracle) (C : Entry 3)
    (y : Bits) (b : Bool) (k d W : ℕ) (g : ℕ → ℝ) :=
  ∀ i, i < 2^k → ∃ a t, Exec P O (state y b 0 (word k i [])) a t ∧ t ≤ d ∧
    if i < W then a.regs 3 = [] ∧ C a (g i) else a = state y b k []

theorem reject_rule (lo : W ≤ 2^k) (hi : 2^k ≤ 2*W) (he : 0 ≤ e)
    (hg : ∀ i, i < W → 0 ≤ g i) (hs : ∑ i ∈ range W, g i = W*e)
    (h : decodeSpec P O C y b k d W g) :
    Flow (reject P) O z (point (state y b k []) (due z k d e)) C := by
  let J := waiting z C y b k d e
  let v := tailCost z k d W e g
  let T : Entry 3 := fun a c => ∃ i, i < 2^k ∧ a = state y b 0 (word k i []) ∧ c = v i
  have hn := fee_nonneg z
  have ha := due_nn z k d he
  have hv : accept T y b k [] v := by
    intro i hi
    refine ⟨?_,i,hi,rfl,rfl⟩
    unfold v tailCost
    split
    · have := hg i (by assumption)
      positivity
    · positivity
  have hd : Flow P O z T J := by
    apply Flow.collect
    rintro _ _ ⟨i,hi,rfl,rfl⟩
    obtain ⟨a,t,hP,ht,hout⟩ := h i hi
    have ht' : 2*(t:ℝ)*fee z ≤ 2*d*fee z :=
      mul_le_mul_of_nonneg_right (by gcongr) hn
    unfold v tailCost
    by_cases hw : i < W
    · rw [if_pos hw] at hout ⊢
      have hi' := hg i hw
      exact (hP.post (z:=z) (B:=J) (show 0 ≤ 2*fee z+g i by positivity)
        (Or.inr ⟨hout.1,g i,hout.2,hi',rfl⟩)).increase (by linarith)
    · rw [if_neg hw] at hout ⊢
      subst a
      exact (hP.post (z:=z) (B:=J) ha (Or.inl ⟨rfl,rfl⟩)).increase (by linarith)
  have body := (roll_rule (O:=O) (z:=z) hv).seq hd
  have hh : Flow (reject P) O z J C := by
    apply loop_rule body
    rintro _ _ (⟨rfl,rfl⟩|⟨hm,u,hu,hu',rfl⟩)
    · refine ⟨ha,fun _ => price z k v,fun _ => ⟨rfl,rfl⟩,?_⟩
      unfold v
      linarith only [pay_trial z k d W g e lo hi hs]
    · refine ⟨by positivity,fun _ => u,?_,by linarith⟩
      intro r
      simpa [nonempty,view,hm] using hu
  exact hh.atPoint (Or.inl ⟨rfl,rfl⟩)

end BitsDraw
end
end BasisSampling.Program
