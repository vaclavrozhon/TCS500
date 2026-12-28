import ComputeFrame

/-! Apply the order and coordinate searches to the very oracle
appearing in the problem. The explicit frame satisfies the flow
and mixing bounds for every starting distribution. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def independence (I : Subsets n → Prop) (S : Subsets n) : Bool := ask I (setBits S)

lemma independence_ok (I : Subsets n → Prop) : Agrees (independence I) I := by
  intro S
  rw [independence,Pass.ask_set,decide_eq_true_eq]

lemma frame_arithmetic {Z : ZMat I p r}
    (h : ∀ i j, |(Z i j : ℝ)| ≤ 2^(2*N p)) (k : ℕ) :
    |(Determinant.compute Z k).1| ≤ 2^(4*N p*k) ∧
      Determinant.Bounded (Determinant.compute Z k).2 (2^(4*N p*k)) := by
  apply Determinant.record_bits (axis_size I p r)
  intro i j
  exact_mod_cast h i j

theorem computed_flow (hn : 0 < n) (hm : matroid I) (hp : Promised I p) :
    let r := orderOf (independence I) p
    let τ := BitsDraw.ref I p r
    let c := condition hm (independence_ok I) τ
    MaxChain I p r ∧ Walk.Flow (stationary I p r) (kernel τ c) (inverseGap p : ℝ)⁻¹ := by
  intro r τ c
  have hr : MaxChain I p r := order_maximal hn hm (independence_ok I) hp
  have hc := conditioned hn hm (independence_ok I) hp hr τ
  exact ⟨hr,flow hm hp hr τ c hc.1 hc.2.1⟩

theorem computed_accuracy (hn : 0 < n) (hm : matroid I) (hp : Promised I p) :
    let r := orderOf (independence I) p
    let τ := BitsDraw.ref I p r
    let c := condition hm (independence_ok I) τ
    let μ := stationary I p r
    ∀ (v : Admissible I p r → ℝ), law v → ∀ q : ℕ,
      let ν := Walk.iterate μ (kernel τ c) v (stepsNeeded p q)
      let d := Walk.dyad q
      (∀ σ, |ν σ - μ σ| ≤ d * μ σ) ∧ law (residual μ ν d) ∧
        ∀ σ, (1-d)*ν σ + d * residual μ ν d σ = μ σ := by
  obtain ⟨hr,h⟩ := computed_flow hn hm hp
  exact fun _ hv q => order_correction hm hp hr h le_rfl hv q

end
end BasisSampling.Program.Minimize
