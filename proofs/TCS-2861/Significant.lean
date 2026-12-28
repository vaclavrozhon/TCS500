import InputParts
import Gates

/-! The significant length of a binary field. Reading from the low
end, keep the index of the last one. Zero has a one-bit encoding. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare
def revBits (n k : ℕ) := (List.range k).map n.testBit

lemma bit_low (n k j : ℕ) (h : j < k) :
    (revBits n k)[j]?.getD false = n.testBit j := by
  rw [revBits,List.getElem?_map,List.getElem?_range h]
  rfl

lemma bit_absent (n j : ℕ) (h : n < 2^j) : n.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt h]
  rfl

def significant (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if n.testBit j then j+1 else significant n j

lemma significant_le (n k : ℕ) : significant n k ≤ k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [significant]; split <;> omega

lemma significant_full (n k : ℕ) (h : n < 2^k) : significant n k = n.log2+1 := by
  induction k with
  | zero =>
    have : n = 0 := by simpa using h
    subst n; rfl
  | succ k ih =>
    rw [significant]
    by_cases hx : n < 2^k
    · simp [bit_absent n k hx,ih hx]
    · have hp : n ≠ 0 := by
        intro e; subst n; exact hx (by positivity)
      have e := (Nat.log2_eq_iff hp).mpr ⟨le_of_not_gt hx,h⟩
      rw [←e,Nat.testBit_log2 hp,if_pos rfl]

theorem Computes.significantLength
    (h : Computes O L x (fun i => revBits (f i) (g i))) (hx : Sized L x)
    (hg : Unary O L x g) (ht : ∀ i, f i < 2^(g i)) :
    Unary O L x (fun i => (f i).log2+1) := by
  have v : Unary O L x (fun i => significant (f i) (g i)) := by
    apply hg.forNat hx (fun i j => marks (significant (f i) j))
    · exact Computes.constant O hx [false]
    · intro κ p j hj
      exact marks_size ((hg.succ.short.reindex p).below
        (fun i => (significant_le _ _).trans (Nat.add_le_add_right (hj i) 1)))
    · intro κ p j hj w hw hi hc hs
      have hh := (hi.seq (h.reindex p)).bitAt hc hw
      apply (hh.choose hw hc.succ hs).congr
      intro i
      rw [bit_low _ _ _ (hj i),significant]
      split <;> rfl
  exact v.congr (fun i => significant_full _ _ (ht i))
end
end BasisSampling.Program.Tape
