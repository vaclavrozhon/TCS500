import CellVolume

/-! A union of cells has exactly the desired order probability under
uniform measure on the body. Finite unions can include every boundary.
No choice of tie-breaking affects the formula. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory

def region (τ : Admissible I p r) (S : Finset (Admissible I p r)) :=
  ⋃ σ ∈ S, cell σ τ

theorem volume_region (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (S : Finset (Admissible I p r)) :
    volume.real (region τ S) = (∑ σ ∈ S, weight I p r σ.val) * volume.real (simplex I p r) := by
  let f (σ : Admissible I p r) := cell σ τ
  have hd : (S : Set _).Pairwise (Function.onFun (AEDisjoint volume) f) :=
    fun _ _ _ _ h => overlap_null hm hp τ h
  unfold region
  rw [measureReal_biUnion_finset₀ hd
    (fun σ _ => (compact_cell hm hp hr σ τ).measurableSet.nullMeasurableSet)
    (fun σ _ => (compact_cell hm hp hr σ τ).measure_ne_top),sum_mul]
  exact sum_congr rfl fun σ _ => volume_cell hm hp hr σ τ

lemma sum_compatible (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    (∑ σ : Admissible I p r, weight I p r σ.val) = ∑ σ, weight I p r σ := by
  let S := univ.filter (compatible I p r)
  have he : ∀ σ, σ ∈ S ↔ compatible I p r σ := by simp [S]
  rw [←sum_subtype S he (weight I p r)]
  apply sum_subset (subset_univ _)
  intro σ _ h
  exact if_neg (mt (he σ).mpr h)

theorem volume_body (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) :
    volume.real (body τ) = (∑ σ, weight I p r σ) * volume.real (simplex I p r) := by
  have he : body τ = region τ univ := by rw [cover hm hp]; simp [region]
  rw [he,volume_region hm hp hr,sum_compatible]

theorem positive_body (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) : 0 < volume.real (body τ) := by
  rw [volume_body hm hp hr]
  exact mul_pos (partition_pos hm hp hr) (positive_simplex I p r)

theorem uniform_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (S : Finset (Admissible I p r)) :
    volume.real (region τ S) / volume.real (body τ) = ∑ σ ∈ S, stationary I p r σ := by
  rw [volume_region hm hp hr,volume_body hm hp hr,
    mul_div_mul_right _ _ (positive_simplex I p r).ne']
  unfold stationary orderLaw
  rw [sum_div]

end Polar
end
end BasisSampling.Program
