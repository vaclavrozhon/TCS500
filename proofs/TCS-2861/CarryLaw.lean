import BinaryNatural

/-! Local laws of the binary adder, subtractor and comparator.
The carry and borrow refer to the bits strictly below position j. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def carry (a b j : ℕ) := decide (2^j ≤ a % 2^j + b % 2^j)
def borrow (a b j : ℕ) := decide (a % 2^j < b % 2^j)
def majority (a b c : Bool) := if a == b then a else c
def parity (a b c : Bool) := (a ^^ b) ^^ c

lemma carry_next (a b j : ℕ) :
    carry a b (j+1) = majority (a.testBit j) (b.testBit j) (carry a b j) := by
  have ha := Nat.mod_lt a (by positivity : 0 < 2^j)
  have hb := Nat.mod_lt b (by positivity : 0 < 2^j)
  unfold carry majority
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=b),Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with ea|ea <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^j) with eb|eb <;>
    simp [ea,eb] <;> omega

lemma borrow_next (a b j : ℕ) :
    borrow a b (j+1) = majority (!(a.testBit j)) (b.testBit j) (borrow a b j) := by
  have ha := Nat.mod_lt a (by positivity : 0 < 2^j)
  have hb := Nat.mod_lt b (by positivity : 0 < 2^j)
  unfold borrow majority
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul (x:=b),Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with ea|ea <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^j) with eb|eb <;>
    simp [ea,eb] <;> omega

lemma sum_bit (a b j : ℕ) :
    (a+b).testBit j = parity (a.testBit j) (b.testBit j) (carry a b j) := by
  unfold parity carry
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div (by positivity : 0 < 2^j)]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^j) with ea|ea <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^j) with eb|eb <;>
    by_cases h : 2^j ≤ a % 2^j + b % 2^j <;>
    simp [ea,eb,h] <;> omega

lemma borrow_sum (a b j : ℕ) : borrow (a+b) b j = carry a b j := by
  have ha := Nat.mod_lt a (by positivity : 0 < 2^j)
  have hb := Nat.mod_lt b (by positivity : 0 < 2^j)
  unfold borrow carry
  rw [Nat.add_mod]
  by_cases e : 2^j ≤ a % 2^j + b % 2^j
  · rw [Nat.mod_eq_sub_mod e,Nat.mod_eq_of_lt (by omega)]
    simp [e]; omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge e)]
    simp [e]

lemma difference_bit (a b j : ℕ) (h : b ≤ a) :
    (a-b).testBit j = parity (a.testBit j) (b.testBit j) (borrow a b j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,add_comm b d,sum_bit,borrow_sum]
  cases d.testBit j <;> cases b.testBit j <;> cases carry d b j <;> rfl
end
end BasisSampling.Program.Tape
