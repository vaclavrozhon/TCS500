import ComparisonBits

/-! A prefix of k bits denotes an integer below 2^k. Its size in
the tests is k, even though its value can be exponentially larger. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def readBits (m k q : ℕ) := k + q + m*(q+k+1) + 1

lemma digit_bits {k a : ℕ} (h : a ≤ 2^k) : Fits k (a:ℚ) := by
  constructor
  · simpa using h
  · simpa using Nat.one_le_two_pow (n:=k)

lemma abs_bits {q : ℕ} {u : ℚ} (h : Fits q u) : Fits q |u| := by
  rcases le_total 0 u with hz|hz
  · rwa [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz]
    exact h.neg

lemma read_bits {k q : ℕ} {u : Row m} (hu : u.Bounded q) (x : Grid m (2^k)) :
    Fits (readBits m k q) (Binary.score u x) ∧ Fits (readBits m k q) (variation u) := by
  have ha := Fits.sum univ (fun j => u.coef j * ((x j).val:ℚ))
    (fun j _ => (hu.2 j).mul (digit_bits (x j).isLt.le))
  have hb := Fits.sum univ (fun j => |u.coef j|) (fun j _ => abs_bits (hu.2 j))
  rw [card_univ,Fintype.card_fin] at ha hb
  refine ⟨((digit_bits (le_refl (2^k))).mul hu.1).add ha,hb.mono ?_⟩
  have h := Nat.mul_le_mul_left m (show q+1 ≤ q+k+1 by omega)
  unfold readBits
  omega

lemma half_bits (m : ℕ) :
    ((Row.project (0 : Fin (m+1))).minus (Row.scalar (1/2))).Bounded 2 :=
  (Row.project_bits _).minus (Row.Bounded.scalar ((Fits.one 0).div Fits.two))

lemma test_poly : Stream.Bounded testBits := by
  have h := Stream.Bounded.arg
  have r : Stream.Bounded rowBudget := (h.add (h.mul (h.add (.const 1)))).add (.const 1)
  have s : Stream.Bounded shiftBits := (Stream.Bounded.const 28).add ((Stream.Bounded.const 6).mul h)
  have a : Stream.Bounded moveBits := ((h.mul ((r.add (.const 1)).add (.const 1))).add
    (h.mul ((r.add s).add (.const 1)))).add (.const 1)
  have b : Stream.Bounded valueBits := h.mul (((Stream.Bounded.const 0).add a).add (.const 1))
  have c : Stream.Bounded capBits := (h.mul ((r.add b).add (.const 1))).add (.const 1)
  exact ((Stream.Bounded.const 1).add ((b.add b).add (.const 1))).add c

lemma read_poly {f g h : ℕ → ℕ} (hf : Stream.Bounded f)
    (hg : Stream.Bounded g) (hh : Stream.Bounded h) :
    Stream.Bounded (fun i => readBits (f i) (g i) (h i)) :=
  ((hg.add hh).add (hf.mul ((hh.add hg).add (.const 1)))).add (.const 1)
end
end BasisSampling.Program.Minimize
