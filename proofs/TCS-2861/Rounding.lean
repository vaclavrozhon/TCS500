import FrameSize

/-! No execution can perform more than a quadratic number of
improvements. At this stage the choice of a profitable replacement
is abstract. The argument does not price the search. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def Improves (τ : Admissible I p r) (c d : Choice I p r) :=
  (∃ i v, d = Function.update c i v) ∧
  2 * |(frame τ c).det| < |(frame τ d).det|

lemma improvement (τ : Admissible I p r) {c : Choice I p r}
    (h : ¬Stable τ (frame τ c)) : ∃ d, Improves τ c d := by
  unfold Stable at h
  push Not at h
  obtain ⟨i,σ,j,hj⟩ := h
  refine ⟨Function.update c i (σ,j),⟨i,(σ,j),rfl⟩,?_⟩
  rw [replacement]
  exact hj

inductive Updates (τ : Admissible I p r) : ℕ → Choice I p r → Prop where
  | start : Updates τ 0 (initial τ)
  | next {k c d} : Updates τ k c → Improves τ c d → Updates τ (k+1) d

lemma growth (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {τ : Admissible I p r} {k : ℕ} {c : Choice I p r} (h : Updates τ k c) :
    (2:ℝ)^k ≤ |(frame τ c).det| * 2^(N p ^ 2) := by
  induction h with
  | start => simpa using seed_bound hm hp hr τ
  | @next k c d _ hd ih =>
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hd.2.le (by positivity)

theorem pivot_count (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {τ : Admissible I p r} {k : ℕ} {c : Choice I p r} (h : Updates τ k c) :
    k ≤ 3 * N p ^ 2 ∧ (frame τ c).det ≠ 0 := by
  have hg := growth hm hp hr h
  constructor
  · have hb := hg.trans (mul_le_mul_of_nonneg_right (frame_bound hm hp hr τ c) (by positivity))
    rw [←pow_add,show 2*N p^2 + N p^2 = 3*N p^2 by omega] at hb
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hb
  · intro he
    rw [he,abs_zero,zero_mul] at hg
    exact (show 0 < (2:ℝ)^k by positivity).not_ge hg

theorem conditioning (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) :
    ∃ (k : ℕ) (c : Choice I p r), Updates τ k c ∧ k ≤ 3*N p^2 ∧
      (frame τ c).det ≠ 0 ∧ Stable τ (frame τ c) ∧
      simplex I p r ⊆ rounded τ (frame τ c) ∧
      ∀ x ∈ rounded τ (frame τ c), ∀ i, |x i| ≤ 2 := by
  by_contra he
  have many (k : ℕ) : ∃ c, Updates τ k c := by
    induction k with
    | zero => exact ⟨_,.start⟩
    | succ k ih =>
      obtain ⟨c,hc⟩ := ih
      have ⟨hb,hn⟩ := pivot_count hm hp hr hc
      have hs : ¬ Stable τ (frame τ c) := fun h =>
        he ⟨k,c,hc,hb,hn,h,inner hm hp hr τ c,fun _ hx => outer hm hp hr τ hn h hx⟩
      obtain ⟨d,hd⟩ := improvement τ hs
      exact ⟨d,.next hc hd⟩
  obtain ⟨c,hc⟩ := many (3*N p^2+1)
  exact (Nat.not_succ_le_self _) (pivot_count hm hp hr hc).1

end Polar
end
end BasisSampling.Program
