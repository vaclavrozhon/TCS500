import ComputeVolume

/-! Bounds on the reduced numerator and denominator of every scalar.
All sizes below are exponents of two. A sign and one extra bit suffice
in addition to this bound. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

structure Fits (b : ℕ) (x : ℚ) : Prop where
  num : x.num.natAbs ≤ 2^b
  den : x.den ≤ 2^b

namespace Fits

variable {a b : ℕ} {x y : ℚ}
lemma mono (h : Fits a x) (hab : a ≤ b) : Fits b x :=
  ⟨h.num.trans (Nat.pow_le_pow_right (by decide) hab),
   h.den.trans (Nat.pow_le_pow_right (by decide) hab)⟩

lemma zero (b : ℕ) : Fits b 0 := by
  constructor <;> simp [Nat.one_le_two_pow]
lemma one (b : ℕ) : Fits b 1 := by
  constructor <;> simp [Nat.one_le_two_pow]
lemma two : Fits 1 2 := by constructor <;> decide +kernel
lemma nat (k : ℕ) : Fits k k := by
  constructor
  · simpa using (@Nat.lt_two_pow_self k).le
  · simpa using (@Nat.one_le_two_pow k)
lemma neg (h : Fits a x) : Fits a (-x) := by
  constructor
  · simpa using h.num
  · simpa using h.den

lemma inv (h : Fits a x) : Fits a x⁻¹ := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_sign]
    split <;> simp [h.den]
  · rw [Rat.den_inv]
    split
    · exact Nat.one_le_two_pow
    · exact h.num

lemma mul (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x*y) := by
  constructor
  · rw [Rat.num_mul,pow_add]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx.num hy.num
  · rw [Rat.den_mul,pow_add]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hx.den hy.den)

lemma div (hx : Fits a x) (hy : Fits b y) : Fits (a+b) (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma add (hx : Fits a x) (hy : Fits b y) : Fits (a+b+1) (x+y) := by
  constructor
  · rw [Rat.num_add,pow_succ,pow_add,Nat.mul_two]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul hx.num hy.den)
      ((Nat.mul_le_mul hy.num hx.den).trans_eq (Nat.mul_comm _ _))
  · rw [Rat.den_add,pow_succ,pow_add,Nat.mul_two]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hx.den hy.den).trans (Nat.le_add_right _ _))

lemma sub (hx : Fits a x) (hy : Fits b y) : Fits (a+b+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Fits b (f i)) :
    Fits (s.card * (b+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).mono (by rw [Nat.add_mul,one_mul]; omega)
end Fits

end Compute
end BasisSampling.Geometry.Exact
