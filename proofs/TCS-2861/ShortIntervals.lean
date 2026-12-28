import BinaryTest

/-! At any fixed values of all the other coordinates, an ambiguous
test restricts the largest-coefficient coordinate to a short interval.
This is a counting argument, independent of the particular coefficients. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

lemma choose_axis (u : Row n) (hu : 0 < variation u) :
    ∃ j, 0 < |u.coef j| ∧ variation u ≤ (n:ℚ)*|u.coef j| := by
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [variation,h] at hu
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |u.coef j|) hn
  have he : variation u ≤ (n:ℚ)*|u.coef j| := calc
    _ ≤ ∑ _ : Fin n, |u.coef j| := Finset.sum_le_sum hj
    _ = _ := by simp
  exact ⟨j,pos_of_mul_pos_right (hu.trans_le he) (by positivity),he⟩

lemma score_diff (u : Row n) (i : Grid n b) (j : Fin n) (r s : Fin b) :
    score u (Function.update i j r) - score u (Function.update i j s) =
      u.coef j * ((r.val:ℚ)-s.val) := by
  rw [score,score,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [mul_sub]
  · intro l _ hl
    simp [Function.update_of_ne hl]

lemma short_interval (u : Row n) (i : Grid n b) (j : Fin n) (r s : Fin b)
    (hj : 0 < |u.coef j|) (h : variation u ≤ (n:ℚ)*|u.coef j|)
    (hr : ambiguous u (Function.update i j r)) (hs : ambiguous u (Function.update i j s)) :
    r.val ≤ s.val + 2*n := by
  have hh : |u.coef j| * |(r.val:ℚ)-s.val| ≤ |u.coef j| * (2*n) := calc
    _ = |score u (Function.update i j r) - score u (Function.update i j s)| := by
      rw [score_diff,abs_mul]
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [hr.2,hs.2,h])
  have he := (le_abs_self _).trans ((mul_le_mul_iff_right₀ hj).mp hh)
  have he' : (r.val:ℚ) ≤ s.val + 2*(n:ℚ) := by linarith only [he]
  exact_mod_cast he'

lemma short_set (s : Finset (Fin b)) (k : ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i.val ≤ j.val + k) :
    s.card ≤ k+1 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s Fin.val hs
  apply Finset.card_le_card_of_injOn (fun i => i.val - j.val)
    (t := Finset.range (k+1)) ?_ ?_ |>.trans
  · exact Finset.card_range _ |>.le
  · intro i hi
    have hh := h i hi j hj
    exact Finset.mem_range.mpr (show i.val-j.val < k+1 by omega)
  · intro i hi l hl he
    have hh := hmin i hi
    have hh' := hmin l hl
    dsimp only at he
    exact Fin.ext (by omega)

lemma section_bound (u : Row n) (i : Grid n b) (j : Fin n)
    (hj : 0 < |u.coef j|) (h : variation u ≤ (n:ℚ)*|u.coef j|) :
    (Finset.univ.filter (fun r => ambiguous u (Function.update i j r))).card ≤ 2*n+1 := by
  apply short_set
  intro r hr s hs
  exact short_interval u i j r s hj h (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2

end Binary
end BasisSampling.Geometry.Exact
