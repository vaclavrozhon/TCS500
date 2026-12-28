import Mixing

/-! Explicit precision and the residual law on the finite chain. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def dyad (q : ℕ) : ℝ := 1 / 2^q

lemma dyad_pos (q : ℕ) : 0 < dyad q := by unfold dyad; positivity
lemma dyad_le (q : ℕ) : dyad q ≤ 1 := by
  unfold dyad
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

lemma precision_bound {B q T : ℕ} (h : Flow μ W φ)
    (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) :
    (1-φ^2)^T / dyad B ≤ dyad B * (dyad q)^2 := by
  have he : 0 ≤ 1-φ^2 := by nlinarith [h.upper,h.lower]
  have hi : (1-φ^2)^T ≤ Real.exp (-φ^2)^T :=
    pow_le_pow_left₀ he (by linarith [Real.add_one_le_exp (-(φ^2))]) _
  rw [← Real.exp_nat_mul] at hi
  have hd : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have aux (k : ℕ) : Real.exp (-(k:ℝ)) ≤ dyad k := by
    unfold dyad
    rw [Real.exp_neg, one_div,show (k:ℝ) = (k:ℝ)*1 by ring,Real.exp_nat_mul]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hd k)
  rw [div_le_iff₀ (dyad_pos B)]
  calc
    _ ≤ Real.exp (↑T * -(φ^2)) := hi
    _ ≤ Real.exp ((-(B:ℝ) + -(q:ℝ)) + (-(B:ℝ) + -(q:ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-(B:ℝ)) * Real.exp (-(q:ℝ)))^2 := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ (dyad B * dyad q)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (aux B) (aux q) (Real.exp_pos _).le (dyad_pos _).le) _
    _ = _ := by ring

/-- Starting with any distribution, T steps suffice for pointwise relative error. -/
theorem pointwise (h : Flow μ W φ) (ν : ℕ → α → ℝ) (hn : ∀ t, law (ν t))
    (hs : ∀ t, stepLaw μ W (ν t) (ν (t+1))) {B q T : ℕ}
    (hmin : ∀ i, dyad B ≤ μ i) (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) (i : α) :
    |ν T i - μ i| ≤ dyad q * μ i := by
  have he := (decay h ν hn hs (dyad_pos B) hmin T).trans (precision_bound h ht)
  apply relative_of_energy h.pos (dyad_pos q) hmin _ i
  apply le_trans _ he
  refine sum_le_sum fun j _ => le_of_eq ?_
  have hp := h.pos j
  dsimp only [err]
  field_simp

theorem perfect (h : Flow μ W φ) (ν : ℕ → α → ℝ) (hn : ∀ t, law (ν t))
    (hs : ∀ t, stepLaw μ W (ν t) (ν (t+1))) {B q T : ℕ}
    (hmin : ∀ i, dyad B ≤ μ i) (ht : 2*((B:ℝ)+q+1) ≤ T*φ^2) :
    law (residual μ (ν T) (dyad q)) ∧ ∀ i, (1-dyad q)*ν T i +
        dyad q * residual μ (ν T) (dyad q) i = μ i := by
  exact correct h.prob (hn T) (dyad_pos q) (dyad_le q)
    (fun i => (le_abs_self _).trans (pointwise h ν hn hs hmin ht i))

end
end BasisSampling.Walk
