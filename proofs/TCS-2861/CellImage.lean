import PolarSupport

/-! The cell is exactly the image of the nonnegative unit simplex
in one coordinate for each non-tight position. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def simplex (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Set (Vector I p r) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

lemma slack_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) (j : Axis I p r) : 0 < slack I p (pre σ.val j.val) :=
  BitsDraw.scaled_pos hm hp hr σ j.val j.property

lemma to_cone (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (z : Vector I p r) :
    (transform σ τ).mulVec ((cellMap σ τ).mulVec z) = (Matrix.diagonal (length σ)).mulVec z := by
  rw [cellMap,Matrix.mulVec_mulVec,←Matrix.mul_assoc,inverse hm hp,Matrix.one_mul]

lemma in_cell (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) {z : Vector I p r} (hz : z ∈ simplex I p r) :
    (cellMap σ τ).mulVec z ∈ cell σ τ := by
  rw [membership hm hp,to_cone hm hp]
  constructor
  · intro j
    rw [Matrix.mulVec_diagonal,length]
    exact mul_nonneg (inv_nonneg.mpr (slack_pos hm hp hr σ j).le) (hz.1 j)
  · refine le_trans (le_of_eq ?_) hz.2
    unfold cost
    apply sum_congr rfl
    intro j _
    rw [Matrix.mulVec_diagonal,length,mul_inv_cancel_left₀ (slack_pos hm hp hr σ j).ne']

theorem cell_image (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) :
    cell σ τ = (cellMap σ τ).mulVec '' simplex I p r := by
  ext x
  constructor
  · intro hx
    rw [membership hm hp] at hx
    let u := (transform σ τ).mulVec x
    let z : Vector I p r := fun j => slack I p (pre σ.val j.val)*u j
    have hz : z ∈ simplex I p r :=
      ⟨fun j => mul_nonneg (slack_pos hm hp hr σ j).le (hx.1 j),hx.2⟩
    have he : (Matrix.diagonal (length σ)).mulVec z = u := by
      funext j
      rw [Matrix.mulVec_diagonal,length]
      exact inv_mul_cancel_left₀ (slack_pos hm hp hr σ j).ne' _
    refine ⟨z,hz,?_⟩
    rw [cellMap,←Matrix.mulVec_mulVec,he]
    unfold u
    rw [Matrix.mulVec_mulVec,inverse hm hp,Matrix.one_mulVec]
  · rintro ⟨z,hz,rfl⟩
    exact in_cell hm hp hr σ τ hz

end Polar
end
end BasisSampling.Program
