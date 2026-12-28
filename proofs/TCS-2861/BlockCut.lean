import RepairProgram

/-! Conductance under products. For a 0-1 function, compare the probability
of disagreement on two independent draws with the probability of disagreement
on one step of the chain. This comparison adds across factors without a
constant loss at each product. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ} {K : ℕ}

def Binary (f : α → ℝ) := ∀ i, f i = 0 ∨ f i = 1

def independent (μ : α → ℝ) (i j : α) := μ i * μ j

lemma complement (f : α → ℝ) (W : α → α → ℝ) :
    tv W (fun i => 1-f i) = tv W f := by
  unfold tv
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show (1-f i)-(1-f j)=f j-f i by ring,abs_sub_comm]

lemma mass_comp (h : law μ) (f : α → ℝ) :
    mass μ (fun i => 1-f i) = 1 - mass μ f := by
  simp only [mass,mul_sub,mul_one,sum_sub_distrib,h.2]

lemma disagree (h : law μ) {f : α → ℝ} (hf : Binary f) :
    tv (independent μ) f = 2 * mass μ f * (1-mass μ f) := by
  have he (i j : α) : independent μ i j * |f i - f j| =
      μ i*f i * (μ j*(1-f j)) + μ i*(1-f i) * (μ j*f j) := by
    unfold independent
    rcases hf i with hi|hi <;> rcases hf j with hj|hj <;> rw [hi,hj] <;> norm_num
  have hc : ∑ i, μ i * (1-f i) = 1 - ∑ i, μ i * f i := mass_comp h f
  unfold tv mass
  simp_rw [he,sum_add_distrib,←mul_sum,←sum_mul,hc]
  ring

omit [Fintype α] in
lemma flag_binary (S : Finset α) : Binary (flag S) := by
  intro i
  simp only [flag]
  split <;> simp

lemma binary_cut (hw : Flow μ W φ) {f : α → ℝ} (hf : Binary f)
    (hs : mass μ f ≤ 1/2) : 4*φ*mass μ f ≤ tv W f := by
  let S := univ.filter (fun i => f i = 1)
  have he : f = flag S := by
    funext i
    rcases hf i with e|e <;> simp [flag,S,e]
  rw [he,mass_flag] at hs ⊢
  exact hw.cut S hs

lemma cut_pair (hw : Flow μ W φ) {f : α → ℝ} (hf : Binary f) :
    2 * φ * tv (independent μ) f ≤ tv W f := by
  have ht := hw.lower
  by_cases hs : mass μ f ≤ 1/2
  · have hh := binary_cut hw hf hs
    rw [disagree hw.prob hf]
    nlinarith only [hh,mul_nonneg ht.le (sq_nonneg (mass μ f))]
  · have hc : Binary (fun i => 1-f i) := by
      intro i
      rcases hf i with e|e <;> simp [e]
    have hh := binary_cut hw hc (by rw [mass_comp hw.prob]; linarith)
    rw [complement,mass_comp hw.prob] at hh
    rw [disagree hw.prob hf]
    nlinarith only [hh,mul_nonneg ht.le (sq_nonneg (1-mass μ f))]

structure Bound (μ : α → ℝ) (W : α → α → ℝ) (K : ℕ) : Prop where
  prob : law μ
  pos : ∀ i, 0 < μ i
  nn : ∀ i j, 0 ≤ W i j
  sym : ∀ i j, W i j = W j i
  row : ∀ i, ∑ j, W i j = μ i
  positive : 0 < K
  cross : ∀ f, Binary f → 2*tv (independent μ) f ≤ (K:ℝ)*tv W f

lemma from_flow (hw : Flow μ W φ) (hk : 0 < K) (hp : (K:ℝ)⁻¹ ≤ φ) :
    Bound μ W K := by
  refine ⟨hw.prob,hw.pos,hw.nn,hw.sym,hw.row,hk,?_⟩
  intro f hf
  have ht : 0 ≤ tv (independent μ) f := sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw.prob.1 i) (hw.prob.1 j)) (abs_nonneg _)
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hh : 1 ≤ φ*K := (inv_le_iff_one_le_mul₀ hk').mp hp
  nlinarith only [mul_le_mul_of_nonneg_right hh ht,
    mul_le_mul_of_nonneg_left (cut_pair hw hf) hk'.le]

lemma to_flow (h : Bound μ W K) : Flow μ W (2*(K:ℝ))⁻¹ := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast h.positive
  have ht : (0:ℝ) < K := by linarith
  refine ⟨h.prob,h.pos,h.nn,h.sym,h.row,by positivity,inv_le_one_of_one_le₀ (by linarith),?_⟩
  intro S hs
  have g := h.cross (flag S) (flag_binary S)
  rw [disagree h.prob (flag_binary S),mass_flag] at g
  have hn := sum_nonneg (s:=S) (fun i _ => h.prob.1 i)
  field_simp
  nlinarith only [g,mul_le_mul_of_nonneg_right hs hn]

end Tensor
end
end BasisSampling.Walk
