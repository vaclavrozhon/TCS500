import Correction

/-! Conductance to a functional inequality, by peeling off level sets.
W is the stationary flow of the nonlazy walk. Both directions cross a cut. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
variable {α : Type} [Fintype α] {μ : α → ℝ} {W : α → α → ℝ} {φ : ℝ}

def mass (μ f : α → ℝ) : ℝ := ∑ i, μ i * f i
def tv (W : α → α → ℝ) (f : α → ℝ) : ℝ := ∑ i, ∑ j, W i j * |f i - f j|
def energy (W : α → α → ℝ) (f : α → ℝ) : ℝ := ∑ i, ∑ j, W i j * (f i - f j)^2

open scoped Classical in
def flag (S : Finset α) (i : α) : ℝ := if i ∈ S then 1 else 0

lemma mass_flag (μ : α → ℝ) (S : Finset α) : mass μ (flag S) = ∑ i ∈ S, μ i := by
  classical
  unfold mass
  simp [flag]

structure Flow (μ : α → ℝ) (W : α → α → ℝ) (φ : ℝ) : Prop where
  prob : law μ
  pos : ∀ i, 0 < μ i
  nn : ∀ i j, 0 ≤ W i j
  sym : ∀ i j, W i j = W j i
  row : ∀ i, ∑ j, W i j = μ i
  lower : 0 < φ
  upper : φ ≤ 1
  cut : ∀ S : Finset α, (∑ i ∈ S, μ i) ≤ 1/2 → 4*φ * (∑ i ∈ S, μ i) ≤ tv W (flag S)

lemma peel (h : Flow μ W φ) (S : Finset α) (hs : ∑ i ∈ S, μ i ≤ 1/2)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hsupp : ∀ i, 0 < f i → i ∈ S) :
    4*φ * mass μ f ≤ tv W f := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hz : ∀ i, f i = 0
    · simp [tv, mass, hz]
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    let A := univ.filter (fun j => 0 < f j)
    obtain ⟨a,ha,hmin⟩ := A.exists_min_image f ⟨i,mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_ne (hf i) (Ne.symm hi)⟩⟩
    have sub : A ⊆ S := fun j hj => hsupp j (mem_filter.mp hj).2
    have ha' : 0 < f a := (mem_filter.mp ha).2
    have hm : ∀ i, i ∉ A → f i = 0 := by
      intro i hi
      exact le_antisymm (le_of_not_gt fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩)) (hf i)
    let g := fun j => f j - f a * flag A j
    have hg : ∀ j, 0 ≤ g j := by
      intro j
      by_cases hj : j ∈ A
      · simpa [g,flag,hj] using hmin j hj
      · simp [g,flag,hj,hf]
    have hga : g a = 0 := by simp [g,flag,ha]
    have sub' : S.erase a ⊂ S := erase_ssubset (sub ha)
    have hmono : ∀ B : Finset α, B ⊆ S → ∑ i ∈ B, μ i ≤ 1/2 :=
      fun B hb => le_trans (sum_le_sum_of_subset_of_nonneg hb (fun j _ _ => h.prob.1 j)) hs
    have ind := ih _ sub' (hmono _ sub'.1) g hg (by
      intro j hj
      apply mem_erase.mpr
      have hj' : j ∈ A := by
        by_contra hn
        simp [g,hm j hn,flag,hn] at hj
      exact ⟨fun e => by rw [e,hga] at hj; exact (lt_irrefl _) hj,sub hj'⟩)
    have me : mass μ g = mass μ f - f a * mass μ (flag A) := by
      unfold mass
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [g]; ring
    have te : tv W g = tv W f - f a * tv W (flag A) := by
      unfold tv
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hj : j ∈ A <;> by_cases hk : k ∈ A
      · simp [g,flag,hj,hk]
      · simp [g,flag,hj,hk,hm k hk,abs_of_nonneg (hf j),
          abs_of_nonneg (sub_nonneg.mpr (hmin j hj))]; ring
      · simp [g,flag,hj,hk,hm j hj,abs_of_nonneg (hf k),
          abs_of_nonpos (sub_nonpos.mpr (hmin k hk))]; ring
      · simp [g,flag,hj,hk]
    rw [me,mass_flag,te] at ind
    nlinarith [mul_le_mul_of_nonneg_left (h.cut A (hmono A sub)) ha'.le]

lemma median (h : Flow μ W φ) (f : α → ℝ) :
    ∃ c : ℝ, (∑ i ∈ univ.filter (fun i => f i < c), μ i) ≤ 1/2 ∧
      (∑ i ∈ univ.filter (fun i => c < f i), μ i) ≤ 1/2 := by
  classical
  have hn : (univ : Finset α).Nonempty := by
    by_contra he
    have := h.prob.2
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at this
    norm_num at this
  let L := fun x => univ.filter (fun i => f i ≤ f x)
  let A := univ.filter (fun x => 1/2 ≤ ∑ i ∈ L x, μ i)
  obtain ⟨x,_,hx⟩ := univ.exists_max_image f hn
  have hu : L x = univ := by ext; simp [L,hx _ (mem_univ _)]
  have mx : x ∈ A := mem_filter.mpr ⟨mem_univ _,by rw [hu,h.prob.2]; norm_num⟩
  obtain ⟨y,hy,hmin⟩ := A.exists_min_image f ⟨x,mx⟩
  refine ⟨f y,?_,?_⟩
  · let B := univ.filter (fun i => f i < f y)
    by_cases he : B.Nonempty
    · obtain ⟨z,hz,hmax⟩ := B.exists_max_image f he
      have sub : B ⊆ L z := fun i hi => mem_filter.mpr ⟨mem_univ _,hmax i hi⟩
      refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => h.prob.1 i)) ?_
      exact le_of_not_gt fun hh => (not_lt_of_ge
        (hmin z (mem_filter.mpr ⟨mem_univ _,hh.le⟩))) (mem_filter.mp hz).2
    · change ∑ i ∈ B, μ i ≤ 1/2
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty]; norm_num
  · have hh : 1/2 ≤ ∑ i ∈ L y, μ i := (mem_filter.mp hy).2
    have eq := sum_filter_add_sum_filter_not univ (fun i => f i ≤ f y) μ
    simp only [not_le,h.prob.2] at eq
    unfold L at hh
    linarith

end
end BasisSampling.Walk
