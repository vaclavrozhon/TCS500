import TargetCounts

/-! Integer implementation of the correction formula starting from the
reference order. An entry of the non-lazy transition matrix is w i j / B.
The only division in the lazy update is absorbed into the common factor 2B.
Even at the very last step, the precision parameter q contributes no factor
to the denominator, since the correction coin is dyadic. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Walk Rare
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def ref (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : Admissible I p r :=
  ⟨r,fun _ _ => rfl⟩
def seed (i : Admissible I p r) : ℕ := if i = ref I p r then 1 else 0
def initial (i : Admissible I p r) : ℝ := seed i

lemma init_law (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    law (initial (I:=I) (p:=p) (r:=r)) := by
  constructor
  · intro i; unfold initial; positivity
  · simp [initial,seed]

lemma mass_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    0 < targetMass I p r := by
  have h : 0 < exceptOne zprod (ref I p r) :=
    prod_pos (fun i _ => zprod_pos hm hp hr i)
  exact lt_of_lt_of_le h (single_le_sum (f:=exceptOne zprod) (fun _ _ => Nat.zero_le _)
    (mem_univ (ref I p r)))

structure Chain (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) where
  W : Admissible I p r → Admissible I p r → ℝ
  φ : ℝ
  flow : Walk.Flow (stationary I p r) W φ
  cut : (inverseGap p : ℝ)⁻¹ ≤ φ
  B : ℕ
  positive : 0 < B
  w : Admissible I p r → Admissible I p r → ℕ
  counts : ∀ i j, (w i j : ℝ) = B * (W i j / stationary I p r i)

namespace Chain
variable (c : Chain I p r)

def approx (q : ℕ) := iterate (stationary I p r) c.W initial (stepsNeeded p q)
def repair (q : ℕ) := residual (stationary I p r) (c.approx q) (dyad q)
def common (q : ℕ) := 1*(2*c.B)^(stepsNeeded p q)
def size (q : ℕ) := targetMass I p r * c.common q
def weights (q : ℕ) :=
  remaining (targetMass I p r) (c.common q) q (exceptOne zprod)
    (walkCounts c.B c.w seed (stepsNeeded p q))

lemma repair_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    law (c.repair q) :=
  (order_correction hm hp hr c.flow c.cut (init_law I p r) q).2.1

theorem repair_records (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    records (c.weights q) (c.size q) (c.repair q) := by
  have h : records seed 1 (initial (I:=I) (p:=p) (r:=r)) := by
    intro i; simp [initial]
  exact remaining_counts (target_records hm hp hr) (walk_counts c.counts h _)
    (c.repair_law hm hp hr q)

lemma repair_sum (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    ∑ i, c.weights q i = c.size q :=
  records_sum (c.repair_records hm hp hr q) (c.repair_law hm hp hr q)

lemma size_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ) :
    0 < c.size q :=
  Nat.mul_pos (mass_pos hm hp hr) (by have := c.positive; unfold common; positivity)

def table (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ)
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs) :
    Table (c.repair q) :=
  asTable (ref I p r) xs hu hall (c.size_pos hm hp hr q)
    (c.repair_law hm hp hr q) (c.repair_records hm hp hr q)

theorem repair_bits (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) (q : ℕ)
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs)
    {b : ℕ} (hb : c.B ≤ 2^b) :
    (c.table hm hp hr q xs hu hall).bits ≤
      n^2 + 2*N p^2*2^(n^2) + (1+b)*stepsNeeded p q := by
  unfold Table.bits table
  rw [size_asTable]
  unfold size common
  simpa only [zero_add] using table_bits (stepsNeeded p q) (target_bound hm hp r) hb
    (by decide : (1:ℕ) ≤ 2^0)

end Chain
end BitsDraw
end
end BasisSampling.Program
