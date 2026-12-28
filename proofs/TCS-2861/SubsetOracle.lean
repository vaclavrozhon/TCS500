import SurvivingBox

/-! The integer separation oracle. A violated coordinate bound
gives a coordinate cut. Otherwise the greedy vector strictly
separates the entire box around a better subset. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
open Walk

def outside (E : Frame n) :=
  Finset.univ.filter (fun i => E.b i < 0 ∨ (E.d:ℤ) < E.b i)

def coordinateCut (E : Frame n) (i j : Fin n) : ℤ :=
  if j = i then (if E.b i < 0 then -1 else 1) else 0

def oracle (f : Subsets n → ℤ) (E : Frame n) : Fin n → ℤ :=
  if h : (outside E).Nonempty then coordinateCut E ((outside E).min' h)
  else gradient f (arrange E)

lemma center_coord (E : Frame n) (i : Fin n) :
    E.center i = (E.b i:ℝ) / E.d := by
  simp [Frame.center,vector,div_eq_inv_mul]

lemma feasible (E : Frame n) (hd : 0 < E.d) (h : ¬(outside E).Nonempty) :
    E.center ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  have hh (i : Fin n) : 0 ≤ E.b i ∧ E.b i ≤ E.d := by
    have hu : i ∉ outside E := fun hi => h ⟨i,hi⟩
    simpa [outside] using hu
  constructor
  · intro i
    rw [Pi.zero_apply,center_coord]
    exact div_nonneg (show (0:ℝ) ≤ (E.b i:ℝ) from by exact_mod_cast (hh i).1) (by positivity)
  · intro i
    rw [center_coord]
    exact (div_le_one (by positivity : 0 < (E.d:ℝ))).mpr (by exact_mod_cast (hh i).2)

lemma coordinate_value (E : Frame n) (i : Fin n) (x : Fin n → ℝ) :
    vector (coordinateCut E i) ⬝ᵥ x = if E.b i < 0 then -x i else x i := by
  by_cases h : E.b i < 0 <;> simp [vector,dotProduct,coordinateCut,h,ite_mul]

lemma outside_separates (E : Frame n) (hd : 0 < E.d) {i : Fin n} (hi : i ∈ outside E)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    vector (coordinateCut E i) ⬝ᵥ x < vector (coordinateCut E i) ⬝ᵥ E.center := by
  rw [coordinate_value,coordinate_value,center_coord]
  by_cases h : E.b i < 0
  · rw [if_pos h,if_pos h,neg_lt_neg_iff]
    exact (div_neg_of_neg_of_pos (by exact_mod_cast h) (by positivity)).trans_le (hx.1 i)
  · have hh := (mem_filter.mp hi).2.resolve_left h
    rw [if_neg h,if_neg h]
    exact lt_of_le_of_lt (hx.2 i) ((one_lt_div (by positivity : 0 < (E.d:ℝ))).mpr
      (by exact_mod_cast hh))

lemma separates (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n)
    (E : Frame n) (hd : 0 < E.d) (hh : ∀ k ≤ n, f S < f (pre (arrange E) k))
    (x : Fin n → ℝ) (hx : x ∈ block (corner S B) (dyad (scale n B))) :
    vector (oracle f E) ⬝ᵥ x < vector (oracle f E) ⬝ᵥ E.center := by
  unfold oracle
  split
  · exact outside_separates E hd (Finset.min'_mem _ _) (corner_inside _ _ hx)
  · rename_i h
    have hu := gap hf E (feasible E hd h) S hh
    have hv := spread hB (arrange E) hx
    linarith

theorem hits (hn : 0 < n) (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    ∃ k < rounds n (scale n B), ∃ j ≤ n, f (pre (arrange (run (oracle f) k)) j) ≤ f S := by
  refine stop hn (oracle f) (fun E => ∃ j ≤ n, f (pre (arrange E) j) ≤ f S)
    (corner S B) (scale n B) (corner_inside S B) ?_
  intro E hd hh
  push Not at hh
  exact separates hf hB S E hd hh

end
end BasisSampling.Program.Minimize
