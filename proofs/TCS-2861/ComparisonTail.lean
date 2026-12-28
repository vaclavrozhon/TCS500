import LeafProbability

/-! Generating k bits per variable gives the uniform grid of
resolution 2^k. After depth + 2n rounds, the fraction of unresolved
prefixes decays at least geometrically. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open Filter Topology
variable {α : Type}

def threshold (t : Plan n α) := t.depth + 2*n
def delay (t : Plan n α) (k : ℕ) :=
  ((t.pending (2^k)).card:ℝ) / ((2^k:ℕ):ℝ)^n
def forced (t : Plan n α) (a : α) (k : ℕ) :=
  ((t.hits a (2^k)).card:ℝ) / ((2^k:ℕ):ℝ)^n

lemma delay_nn (t : Plan n α) (k : ℕ) : 0 ≤ t.delay k := by
  unfold delay
  positivity

lemma delay_one (t : Plan n α) (k : ℕ) : t.delay k ≤ 1 := by
  have hh := Finset.card_le_univ (t.pending (2^k))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  rw [delay,div_le_one (by positivity)]
  exact_mod_cast hh

lemma delay_tail (t : Plan n α) (l : ℕ) :
    t.delay (l+t.threshold) ≤ (1/2:ℝ)^l := by
  let b := 2^(l+t.threshold)
  have hc : 2^t.depth * (2*n+1) ≤ 2^t.threshold := by
    rw [threshold,pow_add]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have he : b = 2^l * 2^t.threshold := pow_add _ _ _
  have hh : (t.pending b).card * 2^l ≤ b^n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t.threshold)
    rw [Nat.mul_assoc,←he]
    exact (delay_count t b).trans (Nat.mul_le_mul_left _ hc)
  rw [delay,one_div,inv_pow,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hh

theorem forced_bounds (t : Plan n α) (a : α) (k : ℕ) :
    t.forced a k ≤ t.chance a ∧ t.chance a ≤ t.forced a k + t.delay k := by
  simpa only [add_div,forced,delay] using chance_bounds (Nat.two_pow_pos k) t a

theorem geometric_limit (t : Plan n α) (a : α) :
    Tendsto (fun l => t.forced a (l+t.threshold)) atTop (𝓝 (t.chance a)) := by
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h : Tendsto (fun l : ℕ => t.chance a - (1/2:ℝ)^l) atTop (𝓝 (t.chance a)) := by
    simpa using (tendsto_const_nhds (x:=t.chance a) (f:=atTop (α:=ℕ))).sub hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro l
    have hu := (forced_bounds t a (l+t.threshold)).2
    exact sub_le_iff_le_add.mpr (hu.trans (add_le_add_right (delay_tail t l) _))
  · intro l
    exact (forced_bounds t a _).1

end Plan
end
end Binary
end BasisSampling.Geometry.Exact
