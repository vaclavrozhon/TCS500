import PlanProbability
import DecoderClock

/-! A finite sequence of independent step plans can be read as
one affine decision tree. Both the dimension and the depth grow
linearly in the number of steps. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}
open Atlas500.GroupC
variable [Fintype α]
open scoped Classical

lemma propagate (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ) (k : ℕ) (j : α) :
    ∑ i, Walk.iterate μ W v k i * lazyRow μ W i j = Walk.iterate μ W v (k+1) j := by
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using
    expectation μ W v (fun i => if i = j then 1 else 0) k

theorem many [DecidableEq α] (μ : α → ℝ) (W : α → α → ℝ) (v : α → ℝ) (i : α)
    (hi : ∀ j, v j = if i = j then 1 else 0) (k : ℕ)
    (h : ∀ j, ∃ t : Plan n α, t.depth ≤ k ∧ ∀ l, t.chance l = lazyRow μ W j l)
    (a : ℕ) :
    ∃ t : Plan (n*a) α, t.depth ≤ k*a ∧ ∀ l, t.chance l = Walk.iterate μ W v a l := by
  choose f hf hg using h
  induction a with
  | zero =>
    refine ⟨.leaf i,Nat.zero_le _,fun j => ?_⟩
    rw [Walk.iterate,hi]
    by_cases hij : i = j <;> simp [chance,region,answer,hij,vol,measureReal_def,unit_measure]
  | succ a ih =>
    obtain ⟨t,ht,hu⟩ := ih
    let e : Fin (n*a) ⊕ Fin n ≃ Fin (n*(a+1)) :=
      finSumFinEquiv.trans (finCongr (Nat.mul_succ n a).symm)
    refine ⟨chain e t f,?_,fun j => ?_⟩
    · rw [Nat.mul_succ k]
      exact depth_chain e t f ht hf
    rw [chance_chain,←propagate]
    exact Finset.sum_congr rfl fun j' _ => by rw [hu,hg]

end BasisSampling.Geometry.Exact.Binary.Plan
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan BitsDraw

theorem ordinary_plan (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) (e : Axis I p r ≃ Fin d) (q : ℕ) :
    ∃ t : Plan ((2*d+2)*stepsNeeded p q) (Admissible I p r),
      t.depth ≤ (comparisonsNeeded n d+2)*stepsNeeded p q ∧
        ∀ j, t.chance j = (counted hm hp hr τ c hn hs).approx q j := by
  let a : Fin d ⊕ Fin d ≃ Fin (2*d) :=
    finSumFinEquiv.trans (finCongr (two_mul d).symm)
  have hi (j : Admissible I p r) : BitsDraw.initial j = if ref I p r = j then 1 else 0 := by
    simp [BitsDraw.initial,BitsDraw.seed,eq_comm]
  exact many (stationary I p r) (kernel τ c) BitsDraw.initial (ref I p r) hi
    (comparisonsNeeded n d+2) (fun i => one_step hm hp hr τ i c hn hs e a) (stepsNeeded p q)

end Polar
end
end BasisSampling.Program
