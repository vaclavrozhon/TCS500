import Search

/-! A negative test on an arbitrary subset gives a better column
in the order obtained by sorting its indicator. Conversely each
failed column inequality has a prefix witness for one sign. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma weighted_ray (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (S : Subsets n) :
    (cellMap σ τ).mulVec (fun j => slack I p (pre σ.val j.val) * ray σ S j) = ray τ S := by
  rw [cellMap,←Matrix.mulVec_mulVec]
  have he : (Matrix.diagonal (length σ)).mulVec
      (fun j => slack I p (pre σ.val j.val) * ray σ S j) = ray σ S := by
    funext j
    rw [Matrix.mulVec_diagonal,length,inv_mul_cancel_left₀ (slack_pos hm hp hr σ j).ne']
  rw [he,coordinates hm hp,ray,through hm hp]
  rfl

lemma sorted_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (V : Square I p r) (i : Axis I p r)
    (S : Subsets n) (hs : ∀ j, 0 ≤ ray σ S j)
    (hb : ∀ j, |(V.updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |V.det|) :
    |cofactor V i (ray τ S)| ≤ 2 * |V.det| * slack I p S := by
  rw [←weighted_ray hm hp hr σ τ S,mix_linear]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ray_cost hm σ S) (by positivity))
  rw [cost,mul_sum]
  apply sum_le_sum
  intro j _
  have hn := mul_nonneg (slack_pos hm hp hr σ j).le (hs j)
  rw [abs_mul,abs_of_nonneg hn,cofactor_value]
  exact mul_le_mul_of_nonneg_right (hb j) hn

lemma prefix_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (V : Square I p r) (i j : Axis I p r)
    (h : |cofactor V i (ray τ (pre σ.val j.val))| ≤ 2 * |V.det| * slack I p (pre σ.val j.val)) :
    |(V.updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |V.det| := by
  have he : (cellMap σ τ).col j = length σ j • ray τ (pre σ.val j.val) := by
    rw [ray_pre hm hp]
    funext k
    simp [Matrix.col,cellMap,Matrix.mul_diagonal,mul_comm]
  rw [←cofactor_value,he,map_smul,smul_eq_mul,abs_mul,length,
    abs_of_pos (inv_pos.mpr (slack_pos hm hp hr σ j)),inv_mul_le_iff₀ (slack_pos hm hp hr σ j),
    mul_comm (slack I p _)]
  exact h

theorem stable_iff (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (V : Square I p r) :
    Stable τ V ↔ ∀ i S, 0 ≤ testValue τ V i 1 S ∧ 0 ≤ testValue τ V i (-1) S := by
  constructor
  · intro h i S
    obtain ⟨σ,hs⟩ := sort_exists hm hp r (mark S)
    have he := abs_le.mp (sorted_bound hm hp hr σ τ V i S hs (h i σ))
    unfold testValue
    constructor <;> linarith
  · intro h i σ j
    apply prefix_bound hm hp hr
    have he := h i (pre σ.val j.val)
    unfold testValue at he
    apply abs_le.mpr
    constructor <;> linarith

theorem locate_column (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (c : Choice I p r) (i : Axis I p r)
    (S : Subsets n) (hs : ∀ j, 0 ≤ ray σ S j)
    (h : testValue τ (frame τ c) i 1 S < 0 ∨ testValue τ (frame τ c) i (-1) S < 0) :
    ∃ j, Improves τ c (Function.update c i (σ,j)) := by
  by_contra he
  have hn (j : Axis I p r) :
      |((frame τ c).updateCol i ((cellMap σ τ).col j)).det| ≤ 2 * |(frame τ c).det| := by
    exact le_of_not_gt fun hh => he ⟨j,⟨i,(σ,j),rfl⟩,by rw [replacement]; exact hh⟩
  have hl := abs_le.mp (sorted_bound hm hp hr σ τ _ i S hs hn)
  unfold testValue at h
  rcases h with h|h <;> linarith

end Polar
end
end BasisSampling.Program
