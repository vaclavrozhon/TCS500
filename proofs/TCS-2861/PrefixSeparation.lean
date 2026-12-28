import GreedyNormal

/-! Sort the integer center numerators. The differences of
consecutive coordinates are nonnegative weights summing to at
most one. A convex combination of the prefix values gives the
value of the greedy affine support at the center. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

def arrange (E : Frame n) : Order n := (Tuple.sort fun i => -E.b i).symm

lemma descending (E : Frame n) : Antitone (E.center ∘ (arrange E).symm) := by
  intro i j hij
  have hh := Tuple.monotone_sort (fun k => -E.b k) hij
  let σ := arrange E
  have he : E.b (σ.symm j) ≤ E.b (σ.symm i) := neg_le_neg_iff.mp hh
  change (E.d:ℝ)⁻¹ * (E.b (σ.symm j):ℝ) ≤ (E.d:ℝ)⁻¹ * (E.b (σ.symm i):ℝ)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

lemma gaps_nn (E : Frame n) (hl : 0 ≤ E.center) (k : ℕ) :
    0 ≤ diff (arrange E) E.center k := by
  rw [diff,sub_nonneg,pos,pos]
  split <;> split
  · exact descending E (show (⟨k-1,by assumption⟩ : Fin n) ≤ ⟨k,by assumption⟩ from
      Fin.mk_le_mk.mpr (by omega))
  · omega
  · exact hl _
  · exact le_rfl

lemma sum_gaps (σ : Order n) (x : Score n) (hx : x ≤ 1) :
    ∑ k ∈ range (n+1), diff σ x k ≤ 1 := by
  have h : ∑ k ∈ range n, diff σ x (k+1) = pos σ x 0 - pos σ x n := by
    simpa [diff] using sum_range_sub' (pos σ x) n
  rw [sum_range_succ',h]
  simp only [diff,Nat.zero_sub,sub_self,add_zero,pos,dif_neg (lt_irrefl n),sub_zero]
  split
  · exact hx _
  · norm_num

lemma center_bound (f : Subsets n → ℤ) (E : Frame n)
    (hx : E.center ∈ Set.Icc (0 : Fin n → ℝ) 1) {b : ℤ}
    (h : ∀ k ≤ n, b ≤ f (pre (arrange E) k)) :
    (b:ℝ) - f ∅ ≤ vector (gradient f (arrange E)) ⬝ᵥ E.center := by
  let σ := arrange E
  have h0 : (b:ℝ) - f ∅ ≤ 0 := by
    have hh := h 0 (Nat.zero_le _)
    rw [pre_zero] at hh
    exact sub_nonpos.mpr (by exact_mod_cast hh)
  change _ ≤ pairing (vector (gradient f σ)) E.center
  rw [by_parts σ]
  apply le_trans (b:=(b-f ∅:ℝ) * ∑ k ∈ range (n+1), diff σ E.center k)
  · nlinarith only [h0,sum_gaps σ _ hx.2]
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have he : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [gradient_prefix _ _ _ he]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast h k he) le_rfl) (gaps_nn E hx.1 k)

theorem gap (hf : Sub f) (E : Frame n) (hx : E.center ∈ Set.Icc (0 : Fin n → ℝ) 1)
    (S : Subsets n) (hh : ∀ k ≤ n, f S < f (pre (arrange E) k)) :
    vector (gradient f (arrange E)) ⬝ᵥ Polar.mark S + 1 ≤
      vector (gradient f (arrange E)) ⬝ᵥ E.center := by
  have hu := center_bound f E hx (b:=f S+1) (fun k hk => hh k hk)
  push_cast at hu
  linarith only [hu,support hf (arrange E) S]

end
end BasisSampling.Program.Minimize
