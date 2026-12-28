import Gap

/-! The evolution of a finite probability vector under the lazy walk.
A direct square estimate avoids any spectral assumptions. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def stepLaw (μ : α → ℝ) (W : α → α → ℝ) (ν ξ : α → ℝ) : Prop :=
  ∀ i, ξ i = (ν i + ∑ j, W j i * (ν j / μ j)) / 2

def err (μ ν : α → ℝ) (i : α) := (ν i - μ i) / μ i

lemma err_id (h : Flow μ W φ) (ν : α → ℝ) (i : α) :
    μ i * err μ ν i = ν i - μ i := by
  rw [err, mul_div_cancel₀ _ (h.pos i).ne']

lemma err_zero (h : Flow μ W φ) {ν : α → ℝ} (hn : law ν) :
    mass μ (err μ ν) = 0 := by
  unfold mass
  simp_rw [err_id h,sum_sub_distrib,h.prob.2,hn.2,sub_self]

lemma start_bound (h : Flow μ W φ) {ν : α → ℝ} (hn : law ν) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ i, m ≤ μ i) : norm2 μ (err μ ν) ≤ 1 / m := by
  have e : ∑ i, (ν i / m - 2*ν i + μ i) = 1/m - 1 := by
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,hn.2,h.prob.2]; ring
  refine le_trans (b := ∑ i, (ν i / m - 2*ν i + μ i)) ?_ (by rw [e]; linarith)
  refine sum_le_sum fun i _ => ?_
  have hi := h.pos i
  have hw : ν i ≤ 1 := (single_le_sum (f := ν) (fun j _ => hn.1 j) (mem_univ i)).trans_eq hn.2
  have he : ν i ^ 2 / μ i ≤ ν i / m := by
    rw [div_le_div_iff₀ hi hm]
    calc
      _ ≤ ν i * m := mul_le_mul_of_nonneg_right (by nlinarith [hn.1 i]) hm.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin i) (hn.1 i)
  have he' : μ i * err μ ν i ^ 2 = ν i ^ 2 / μ i - 2*ν i + μ i := by
    unfold err
    field_simp
    ring
  dsimp only
  rw [he']
  linarith

lemma step_err (h : Flow μ W φ) {ν ξ : α → ℝ} (hs : stepLaw μ W ν ξ) (i : α) :
    μ i * err μ ξ i = ∑ j, W i j * ((err μ ν i + err μ ν j) / 2) := by
  rw [err_id h,hs]
  calc
    _ = (∑ j, W i j * (err μ ν i / 2)) +
        (∑ j, (W j i * (ν j / μ j) - W i j) / 2) := by
      rw [← sum_mul,← sum_div,sum_sub_distrib,h.row,mul_div_assoc',err_id h]
      ring
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have e : err μ ν j = ν j / μ j - 1 := by
        rw [err,sub_div,div_self (h.pos j).ne']
      rw [h.sym j i,e]
      ring

lemma one_step (h : Flow μ W φ) {ν ξ : α → ℝ} (hn : law ν) (hs : stepLaw μ W ν ξ) :
    norm2 μ (err μ ξ) ≤ (1-φ^2) * norm2 μ (err μ ν) := by
  let f := err μ ν
  let g := err μ ξ
  let a := fun i j => (f i+f j)/2
  have hs' : ∀ i, μ i * g i = ∑ j, W i j * a i j := step_err h hs
  have le : norm2 μ g ≤ ∑ i, ∑ j, W i j * a i j ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    have e : μ i * g i ^ 2 = ∑ j, W i j * (2*g i*a i j - (g i)^2) := by
      calc
        _ = 2*g i*(∑ j, W i j*a i j) - (∑ j, W i j) * (g i)^2 := by
          rw [← hs',h.row]; ring
        _ = _ := by
          rw [mul_sum,sum_mul,← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by ring
    dsimp only
    rw [e]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (a i j-g i)]) (h.nn i j)
  have eq : (∑ i, ∑ j, W i j * a i j ^ 2) =
      (mass μ (fun i => f i ^ 2) + mass μ (fun i => f i ^ 2)) / 2 - energy W f / 4 := by
    rw [← left_marg h (fun i => f i ^ 2)]
    -- Replace just the second copy by the column sum.
    have ex := (left_marg h (fun i => f i ^ 2)).trans (right_marg h (fun i => f i^2)).symm
    conv_rhs => lhs; lhs; rhs; rw [ex]
    unfold energy
    rw [← sum_add_distrib, sum_div,sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_div,sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by dsimp only [a]; ring
  change norm2 μ g ≤ (1-φ^2) * norm2 μ f
  rw [eq] at le
  have he : 4*φ^2*norm2 μ f ≤ energy W f := gap h f (err_zero h hn)
  change norm2 μ g ≤ (norm2 μ f + norm2 μ f)/2 - energy W f/4 at le
  linarith only [he,le]

theorem decay (h : Flow μ W φ) (ν : ℕ → α → ℝ) (hn : ∀ t, law (ν t))
    (hs : ∀ t, stepLaw μ W (ν t) (ν (t+1))) {m : ℝ} (hm : 0 < m)
    (hmin : ∀ i, m ≤ μ i) (T : ℕ) :
    norm2 μ (err μ (ν T)) ≤ (1-φ^2)^T / m := by
  have hh : 0 ≤ 1-φ^2 := by nlinarith [h.upper,h.lower]
  induction T with
  | zero => rw [pow_zero]; exact start_bound h (hn 0) hm hmin
  | succ t ih =>
    rw [pow_succ',mul_div_assoc]
    exact (one_step h (hn t) (hs t)).trans (mul_le_mul_of_nonneg_left ih hh)

end
end BasisSampling.Walk
