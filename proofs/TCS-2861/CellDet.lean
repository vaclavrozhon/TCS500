import Coordinates

/-! Integer changes of gap coordinates preserve volume. The change to
simplex coordinates has the product of reciprocal slacks as Jacobian. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def intTransform (σ τ : Admissible I p r) : Matrix (Axis I p r) (Axis I p r) ℤ :=
  Matrix.of (fun i j => ∑ z ∈ pre τ.val j.val,
    ((if (σ.val z).val = i.val-1 then (1:ℤ) else 0) -
      (if (σ.val z).val = i.val then (1:ℤ) else 0)))

lemma int_map (σ τ : Admissible I p r) :
    (Int.castRingHom ℝ).mapMatrix (intTransform σ τ) = transform σ τ := by
  ext i j
  change ((intTransform σ τ i j : ℤ) : ℝ) = col τ (slope σ i) j
  simp [intTransform,col,prefixSum,slope,atom]

lemma det_map (σ τ : Admissible I p r) :
    ((intTransform σ τ).det:ℝ) = (transform σ τ).det := by
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det,int_map]

theorem unimodular (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r) :
    |(transform σ τ).det| = 1 := by
  have he : (intTransform σ τ).det * (intTransform τ σ).det = 1 := by
    have hu : ((intTransform σ τ).det:ℝ) * (intTransform τ σ).det = 1 := by
      rw [det_map,det_map,←Matrix.det_mul,inverse hm hp,Matrix.det_one]
    exact_mod_cast hu
  rw [←det_map]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with h|h <;> simp [h]

def length (σ : Admissible I p r) (j : Axis I p r) :=
  (slack I p (pre σ.val j.val))⁻¹
def cellMap (σ τ : Admissible I p r) :=
  transform τ σ * Matrix.diagonal (length σ)

lemma det_scale (σ : Admissible I p r) :
    (Matrix.diagonal (length σ)).det = weight I p r σ.val := by
  rw [Matrix.det_diagonal,weight,if_pos σ.property]
  let S := free I p r
  let f (j : ℕ) := (slack I p (pre σ.val j))⁻¹
  have h : ∀ i, i ∈ S ↔ i ∈ free I p r := fun _ => Iff.rfl
  exact (prod_subtype S h f).symm

theorem jacobian (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) :
    |(cellMap σ τ).det| = weight I p r σ.val := by
  rw [cellMap,Matrix.det_mul,abs_mul,unimodular hm hp,one_mul,det_scale,
    abs_of_pos (weight_pos hm hp hr σ.property)]

end Polar
end
end BasisSampling.Program
