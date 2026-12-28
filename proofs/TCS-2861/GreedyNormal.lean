import SeparationOracle

/-! The integer greedy vector of a submodular function supports
the function at every prefix of the chosen order. Summation over
an arbitrary subset gives the corresponding lower bound. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

def Sub (f : Subsets n → ℤ) := Submodular (fun S => (f S:ℝ))
def gradient (f : Subsets n → ℤ) (σ : Order n) (i : Fin n) :=
  f (pre σ ((σ i).val+1)) - f (pre σ (σ i).val)

lemma diminishing (hf : Sub f) {i : Fin n} {S T : Subsets n}
    (hs : S ⊆ T) (hi : i ∉ T) :
    f (insert i T) - f T ≤ f (insert i S) - f S := by
  have ha : insert i S ∪ T = insert i T := by
    ext j
    simp only [mem_union,mem_insert]
    exact ⟨fun h => h.elim (fun h => h.imp_right (@hs j)) Or.inr,fun h => h.imp_left Or.inl⟩
  have hb : insert i S ∩ T = S := by
    ext j
    simp only [mem_inter,mem_insert]
    constructor
    · rintro ⟨rfl|h,hj⟩
      · contradiction
      · exact h
    · exact fun h => ⟨Or.inr h,hs h⟩
  have hh := hf (insert i S) T
  simp only [ha,hb] at hh
  have h : f (insert i T) + f S ≤ f (insert i S) + f T := by exact_mod_cast hh
  omega

lemma sum_lower (hf : Sub f) (σ : Order n) (S : Subsets n) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ S ∩ pre σ k, gradient f σ i ≤ f (S ∩ pre σ k) - f ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let j : Fin n := σ.symm ⟨k,hk⟩
    have hj : (σ j).val = k := by simp [j]
    have he := pre_step σ j
    rw [hj] at he
    have hh := ih (by omega)
    rw [he]
    by_cases h : j ∈ S
    · have hS : S ∩ insert j (pre σ k) = insert j (S ∩ pre σ k) := by
        ext i
        by_cases hi : i = j <;> simp [hi,h]
      have h0 : j ∉ pre σ k := by simp [hj]
      rw [hS,sum_insert (by simp [h0]),gradient,hj,he]
      have ha := diminishing hf (inter_subset_right (s₁:=S)) h0
      omega
    · have hS : S ∩ insert j (pre σ k) = S ∩ pre σ k := by
        ext i
        by_cases hi : i = j <;> simp [hi,h]
      rwa [hS]

lemma support (hf : Sub f) (σ : Order n) (S : Subsets n) :
    vector (gradient f σ) ⬝ᵥ Polar.mark S ≤ (f S:ℝ) - f ∅ := by
  have hu := sum_lower hf σ S n le_rfl
  rw [pre_all,inter_univ] at hu
  simp only [dotProduct,vector,Polar.mark,mul_ite,mul_one,mul_zero,←sum_filter,
    filter_mem_eq_inter,univ_inter]
  exact_mod_cast hu

lemma gradient_prefix (f : Subsets n → ℤ) (σ : Order n) (k : ℕ) (hk : k ≤ n) :
    prefixSum σ (vector (gradient f σ)) k = (f (pre σ k):ℝ) - f ∅ := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    have hh := Polar.increment σ (vector (gradient f σ)) ⟨k,hk⟩
    simp only [vector,gradient,Equiv.apply_symm_apply,Int.cast_sub] at hh
    specialize ih (by omega)
    linarith

end
end BasisSampling.Program.Minimize
