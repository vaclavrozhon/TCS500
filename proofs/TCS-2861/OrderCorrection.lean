import MinMass
/-! An explicit number of walk steps for the promised instances.
The flow and its conductance are the geometric inputs still needed. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

abbrev Admissible (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  {σ : Order n // compatible I p r σ}

def stationary (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Admissible I p r → ℝ := fun σ => orderLaw I p r σ.val

lemma ignore_forbidden (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n)
    (f : Order n → ℝ) :
    ∑ σ, stationary I p r σ * f σ.val = ∑ σ, orderLaw I p r σ * f σ := by
  let S := univ.filter (compatible I p r)
  have he : ∀ σ, σ ∈ S ↔ compatible I p r σ := by simp [S]
  unfold stationary
  rw [← sum_subtype S he (fun σ => orderLaw I p r σ * f σ)]
  apply sum_subset (subset_univ _)
  intro σ _ h
  simp [orderLaw,weight,mt (he σ).mpr h]

lemma stationary_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    law (stationary I p r) := by
  refine ⟨fun σ => (law_orders hm hp hr).1 σ.val,?_⟩
  simpa only [mul_one,(law_orders hm hp hr).2] using ignore_forbidden I p r (fun _ => 1)

def inverseGap (p : Fin n → ℚ) := 65536 * (N p)^3
def stepsNeeded (p : Fin n → ℚ) (q : ℕ) :=
  2 * (4*N p ^ 2 + q + 1) * (inverseGap p)^2

lemma time_bound {φ : ℝ} (hφ : (inverseGap p : ℝ)⁻¹ ≤ φ) (q : ℕ) :
    2 * (((4 * N p^2 : ℕ) : ℝ)+q+1) ≤ stepsNeeded p q * φ^2 := by
  have hn : (0:ℝ) < inverseGap p := by unfold inverseGap N; positivity
  have he : 1 ≤ (inverseGap p : ℝ) * φ := by
    rw [mul_comm,← inv_le_iff_one_le_mul₀ hn]
    exact hφ
  have he' : (1:ℝ) ≤ (inverseGap p : ℝ)^2 * φ^2 := by
    rw [←mul_pow]
    nlinarith
  unfold stepsNeeded
  push_cast
  rw [mul_assoc (2 * _)]
  exact le_mul_of_one_le_right (by positivity) he'

theorem order_correction (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {W : Admissible I p r → Admissible I p r → ℝ} {φ : ℝ}
    (h : Walk.Flow (stationary I p r) W φ) (hφ : (inverseGap p : ℝ)⁻¹ ≤ φ)
    {v : Admissible I p r → ℝ} (hv : law v) (q : ℕ) :
    let μ := stationary I p r
    let ν := Walk.iterate μ W v (stepsNeeded p q)
    let d := Walk.dyad q
    (∀ σ, |ν σ - μ σ| ≤ d * μ σ) ∧ law (residual μ ν d) ∧
      ∀ σ, (1-d)*ν σ + d * residual μ ν d σ = μ σ := by
  exact Walk.finite_walk_correction h hv
    (fun σ => order_min hm hp hr σ.property) (time_bound hφ q)

end
end BasisSampling.Program
