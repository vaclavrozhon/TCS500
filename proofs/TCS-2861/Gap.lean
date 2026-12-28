import Cuts

/-! Conductance to the variance bound, with constants for a half-lazy chain. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def norm2 (μ f : α → ℝ) : ℝ := mass μ fun i => f i ^ 2

lemma left_marg (h : Flow μ W φ) (f : α → ℝ) :
    ∑ i, ∑ j, W i j * f i = mass μ f := by
  simp_rw [← sum_mul,h.row]; rfl

lemma right_marg (h : Flow μ W φ) (f : α → ℝ) :
    ∑ i, ∑ j, W i j * f j = mass μ f := by
  rw [sum_comm]
  refine Eq.trans ?_ (left_marg h f)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.sym]

lemma square_bound (a b r : ℝ) :
    r * |a^2-b^2| ≤ (a-b)^2 + (r^2/2)*(a^2+b^2) := by
  rw [show a^2-b^2=(a-b)*(a+b) by ring, abs_mul]
  nlinarith only [sq_nonneg (|a-b| - r/2*|a+b|),
    sq_abs (a-b),congrArg (fun x : ℝ => r^2*x) (sq_abs (a+b)),sq_nonneg (r*(a-b))]

lemma upper_tv (h : Flow μ W φ) (f : α → ℝ) (r : ℝ) :
    r * tv W (fun i => f i ^ 2) ≤ energy W f + r^2 * norm2 μ f := by
  have he : norm2 μ f + norm2 μ f = ∑ i, ∑ j, W i j * (f i ^2 + f j ^2) := by
    simp_rw [mul_add,sum_add_distrib]
    exact congrArg₂ (·+·) (left_marg h (fun i => f i ^2)).symm (right_marg h (fun i => f i ^2)).symm
  have he' : r^2 * norm2 μ f = (r^2/2)*(norm2 μ f + norm2 μ f) := by ring
  rw [he',he]
  unfold tv energy
  rw [mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  convert mul_le_mul_of_nonneg_left (square_bound (f i) (f j) r) (h.nn i j) using 1 <;> ring

lemma small_gap (h : Flow μ W φ) (f : α → ℝ) (S : Finset α)
    (hs : ∑ i ∈ S, μ i ≤ 1/2) (supp : ∀ i, 0 < (f i)^2 → i ∈ S) :
    4*φ^2*norm2 μ f ≤ energy W f := by
  have hl := peel h S hs (fun i => f i ^ 2) (fun _ => sq_nonneg _) supp
  change 4*φ*norm2 μ f ≤ _ at hl
  have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*φ by linarith [h.lower])
  linarith only [ht,upper_tv h f (2*φ)]

lemma max_pair (a b c : ℝ) :
    (max (a-c) 0-max (b-c) 0)^2 + (max (c-a) 0-max (c-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a c with h1|h1 <;> rcases le_total b c with h2|h2
  · rw [max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr h2),
      max_eq_left (sub_nonneg.mpr h1),max_eq_left (sub_nonneg.mpr h2)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr h1),max_eq_left (sub_nonneg.mpr h2),
      max_eq_left (sub_nonneg.mpr h1),max_eq_right (sub_nonpos.mpr h2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · rw [max_eq_left (sub_nonneg.mpr h1),max_eq_right (sub_nonpos.mpr h2),
      max_eq_right (sub_nonpos.mpr h1),max_eq_left (sub_nonneg.mpr h2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · rw [max_eq_left (sub_nonneg.mpr h1),max_eq_left (sub_nonneg.mpr h2),
      max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr h2)]
    exact le_of_eq (by ring)

theorem gap (h : Flow μ W φ) (f : α → ℝ) (hf : mass μ f = 0) :
    4*φ^2*norm2 μ f ≤ energy W f := by
  obtain ⟨c,hc1,hc2⟩ := median h f
  let l := fun i => max (c-f i) 0
  let u := fun i => max (f i-c) 0
  have hl := small_gap h l _ hc1 (by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_not_ge ?_⟩
    intro he
    simp [l,max_eq_right (sub_nonpos.mpr he)] at hi)
  have hu := small_gap h u _ hc2 (by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_not_ge ?_⟩
    intro he
    simp [u,max_eq_right (sub_nonpos.mpr he)] at hi)
  have hnorm : norm2 μ f + c^2 = norm2 μ u + norm2 μ l := by
    have hc : c^2 = c^2*(∑ i, μ i) - 2*c*mass μ f := by rw [h.prob.2,hf]; ring
    rw [hc]
    unfold norm2 mass
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [u,l]
    rcases le_total (f i) c with ha | ha
    · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr ha)]; ring
    · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr ha)]; ring
  have et : energy W u + energy W l ≤ energy W f := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (max_pair _ _ _) (h.nn i j)
  have hh : norm2 μ f ≤ norm2 μ u + norm2 μ l := by linarith [sq_nonneg c]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*φ^2)).trans
    (by rw [mul_add]; exact (add_le_add hu hl).trans et)
end
end BasisSampling.Walk
