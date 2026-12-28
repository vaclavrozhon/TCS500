import TensorCounts

/-! From arbitrary finite product trees of rational block walks to the
joint-chain interface used in the correction proof. The size parameter
for a leaf can be its number of ground elements. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} {W : α → α → ℝ} {V : β → β → ℝ} {K L : ℕ}

structure Block (μ : α → ℝ) (m : ℕ) where
  W : α → α → ℝ
  K : ℕ
  cut : Bound μ W K
  small : K ≤ 65536*m^3
  A : ℕ
  positive : 0 < A
  u : α → α → ℕ
  counts : ∀ i j, (u i j:ℝ) = A*(W i j / μ i)

namespace Block
variable {m n : ℕ}

def join (c : Block μ m) (d : Block ν n) : Block (joint μ ν) (m+n) where
  W := sweep μ ν c.W d.W c.K d.K
  K := c.K+d.K
  cut := tensorize c.cut d.cut
  small := union_limit m n c.small d.small
  A := unionDen c.A d.A c.K d.K
  positive := Nat.mul_pos
    (Nat.mul_pos (Nat.add_pos_left c.cut.positive _) c.positive) d.positive
  u := unionCount c.A d.A c.K d.K c.u d.u
  counts := union_counts c.cut d.cut c.counts d.counts

def relabeling (e : α ≃ β) (he : ∀ i, μ i = ν (e i)) (c : Block ν n) :
    Block μ n where
  W := rename e c.W
  K := c.K
  cut := relabel e he c.cut
  small := c.small
  A := c.A
  positive := c.positive
  u := fun i j => c.u (e i) (e j)
  counts := by intro i j; rw [c.counts,he]; rfl

def singleton [Unique α] : Block (fun _ : α => 1) 1 where
  W := fun _ _ => 1
  K := 1
  cut := by
    refine ⟨⟨fun _ => zero_le_one,by simp⟩,fun _ => zero_lt_one,
      fun _ _ => zero_le_one,fun _ _ => rfl,fun _ => by simp,by decide,?_⟩
    intro f _
    simp [tv,independent]
  small := by decide
  A := 1
  positive := by decide
  u := fun _ _ => 1
  counts := by simp

open Program in
def full {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    (c : Block (stationary I p r) n) : BitsDraw.Chain I p r where
  W := c.W
  φ := (2*(c.K:ℝ))⁻¹
  flow := to_flow c.cut
  cut := gap_bound p c.small c.cut.positive
  B := c.A
  positive := c.positive
  w := c.u
  counts := c.counts

theorem join_bits (c : Block μ m) (d : Block ν n)
    {a b k : ℕ} (ha : c.A ≤ 2^a) (hb : d.A ≤ 2^b)
    (hk : 65536*(m+n)^3 ≤ 2^k) : (c.join d).A ≤ 2^(k+a+b) := by
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul ((union_limit m n c.small d.small).trans hk) ha) hb
end Block

end Tensor
end
end BasisSampling.Walk
