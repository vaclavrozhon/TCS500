import BinaryDivision

/-! Euclid's algorithm. One pass performs two divisions so the
second integer loses at least one bit unless it is already zero. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

namespace Euclid
def step (s : ℕ × ℕ) :=
  if s.2 = 0 then s else (s.2,s.1 % s.2)

lemma step_gcd (s : ℕ × ℕ) : (step s).1.gcd (step s).2 = s.1.gcd s.2 := by
  unfold step
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm s.1,Nat.gcd_rec s.2 s.1,Nat.gcd_comm]

lemma step_le (s : ℕ × ℕ) : max (step s).1 (step s).2 ≤ max s.1 s.2 := by
  unfold step
  split
  · exact le_rfl
  · exact max_le (le_max_right _ _) ((Nat.mod_le _ _).trans (le_max_left _ _))

lemma shrink (s : ℕ × ℕ) : (step (step s)).2*2 ≤ s.2 := by
  rcases s with ⟨a,b⟩
  by_cases hb : b = 0
  · simp [step,hb]
  have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  by_cases hz : a % b = 0
  · simp [step,hb,hz]
  have hu := Nat.mod_lt b (Nat.pos_of_ne_zero hz)
  have hl : b % (a % b) ≤ b - a % b := by
    rw [Nat.mod_eq_sub_mod hr.le]
    exact Nat.mod_le _ _
  simp only [step,hb,hz,if_false]
  omega

def state (s : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | k+1 => step (step (state s k))

lemma bounded (s : ℕ × ℕ) (k : ℕ) :
    max (state s k).1 (state s k).2 ≤ max s.1 s.2 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (step_le _).trans ((step_le _).trans ih)

lemma invariant (s : ℕ × ℕ) (k : ℕ) : (state s k).1.gcd (state s k).2 = s.1.gcd s.2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,step_gcd,step_gcd,ih]

lemma size (s : ℕ × ℕ) (k : ℕ) : (state s k).2 * 2^k ≤ s.2 := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state,pow_succ',←mul_assoc]
    exact (Nat.mul_le_mul_right _ (shrink _)).trans ih

lemma finish (s : ℕ × ℕ) : (state s (s.2.log2+1)).1 = s.1.gcd s.2 := by
  have he : (state s (s.2.log2+1)).2 = 0 := by
    by_contra h
    have e := (Nat.mul_le_mul_right (2^(s.2.log2+1)) (Nat.pos_of_ne_zero h)).trans
      (size s (s.2.log2+1))
    change 1 * 2^(s.2.log2+1) ≤ s.2 at e
    rw [one_mul] at e
    exact (not_le_of_gt Nat.lt_log2_self) e
  have hh := invariant s (s.2.log2+1)
  rwa [he,Nat.gcd_zero_right] at hh
end Euclid
end
end BasisSampling.Program.Tape
