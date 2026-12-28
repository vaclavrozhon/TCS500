import CellDet

/-! Half-space description of the common body. In the cone of a
compatible order, its greedy basis simultaneously saturates every prefix
inequality, so just one of these half-spaces is active. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def normal (σ : Admissible I p r) (i : Fin n) :=
  (if i ∈ chosen I σ.val then (1:ℝ) else 0) - (p i:ℝ)

lemma normal_sum (σ : Admissible I p r) (τ : Order n) (k : ℕ) :
    prefixSum τ (normal σ) k = ((chosen I σ.val ∩ pre τ k).card : ℝ) -
      ∑ i ∈ pre τ k, (p i:ℝ) := by
  unfold prefixSum normal
  rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : (pre τ k).filter (fun i => i ∈ chosen I σ.val) = chosen I σ.val ∩ pre τ k := by
    ext i
    simp [and_comm]
  rw [h]

lemma greedy_eq (hm : matroid I) (σ : Admissible I p r) (k : ℕ) (hk : k ≤ n) :
    prefixSum σ.val (normal σ) k = slack I p (pre σ.val k) := by
  rw [normal_sum,slack,(greedy_best hm σ.val k hk).eq]

lemma greedy_le (hm : matroid I) (σ : Admissible I p r) (τ : Order n) (k : ℕ) :
    prefixSum τ (normal σ) k ≤ slack I p (pre τ k) := by
  rw [normal_sum,slack]
  refine sub_le_sub ?_ le_rfl
  exact_mod_cast rk_ge (inter_subset_right (s₁:=chosen I σ.val) (s₂:=pre τ k))
    (hm.2.1 _ _ inter_subset_left (chosen_base hm σ.val).1)

lemma normal_flat (hm : matroid I) (σ : Admissible I p r) :
    Flat I p r (normal σ) := by
  intro k hk
  rw [←σ.property k hk]
  change prefixSum σ.val (normal σ) k = 0
  have h := mem_filter.mp hk
  rw [greedy_eq hm _ _ (Nat.le_of_lt_succ (mem_range.mp h.1)),σ.property k hk,h.2]

def body (τ : Admissible I p r) : Set (Vector I p r) :=
  {x | ∀ υ : Admissible I p r, eval τ (normal υ) x ≤ 1}

def cell (σ τ : Admissible I p r) : Set (Vector I p r) :=
  {x | x ∈ body τ ∧ ∀ j, 0 ≤ (transform σ τ).mulVec x j}

def cost (σ : Admissible I p r) (x : Vector I p r) :=
  ∑ j : Axis I p r, slack I p (pre σ.val j.val) * x j

lemma polar_support (hm : matroid I) (σ υ : Admissible I p r)
    (x : Vector I p r) (hx : ∀ i, 0 ≤ x i) :
    eval σ (normal υ) x ≤ cost σ x := by
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (greedy_le hm υ σ.val j.val) (hx j))

lemma attain (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r) (x : Vector I p r) :
    eval σ (normal σ) x = cost σ x := by
  apply sum_congr rfl
  intro j _
  rw [col,greedy_eq hm _ _ (bounds hm hp j).2.le]

lemma covariant (hm : matroid I) (hp : Promised I p)
    (σ τ υ : Admissible I p r) (x : Vector I p r) :
    eval σ (normal υ) ((transform σ τ).mulVec x) = eval τ (normal υ) x := by
  rw [coordinates hm hp,←flat_eval (normal_flat hm υ),evaluate]

lemma membership (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (x : Vector I p r) :
    x ∈ cell σ τ ↔
      (∀ j, 0 ≤ (transform σ τ).mulVec x j) ∧ cost σ ((transform σ τ).mulVec x) ≤ 1 := by
  constructor
  · rintro ⟨hb,hx⟩
    refine ⟨hx,?_⟩
    rw [←attain hm hp,covariant hm hp]
    exact hb σ
  · rintro ⟨hx,h⟩
    refine ⟨fun υ => ?_,hx⟩
    rw [←covariant hm hp σ]
    exact (polar_support hm σ υ _ hx).trans h

end Polar
end
end BasisSampling.Program
