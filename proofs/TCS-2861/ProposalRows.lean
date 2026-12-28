import SpacingRows

/-! The inverse of the frame cancels before testing the proposal.
Work in the original coordinates and add the image of the small
displacement to the sampled cell point. Each row uses only rational
data, the two orderings and independence queries. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}

def querySlack (O : Subsets n → Bool) (p : Fin n → ℚ) (S : Subsets n) : ℚ :=
  (rankQuery O S:ℚ) - ∑ i ∈ S, p i

def queryCell (O : Subsets n → Bool) (τ σ : Admissible I p r) (i j : Axis I p r) :=
  changeQ τ σ i j * (querySlack O p (pre σ.val j.val))⁻¹

def queryFrame (O : Subsets n → Bool) (τ : Admissible I p r)
    (c : Choice I p r) (i j : Axis I p r) :=
  queryCell O τ (c j).1 i (c j).2

lemma querySlack_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (S : Subsets n) :
    (querySlack O p S:ℝ) = slack I p S := by
  simp [querySlack,rank_eq hm ho,slack]

lemma queryCell_eq (hm : matroid I) (ho : Agrees O I) (τ σ : Admissible I p r)
    (i j : Axis I p r) : (queryCell O τ σ i j:ℝ) = cellMap σ τ i j := by
  rw [queryCell,Rat.cast_mul,Rat.cast_inv,changeQ_eq,querySlack_eq hm ho,
    cellMap,Matrix.mul_diagonal,length]

lemma queryFrame_eq (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (i j : Axis I p r) : (queryFrame O τ c i j:ℝ) = frame τ c i j :=
  queryCell_eq hm ho _ _ _ _

def offset (N : ℕ) (s : Bool) (k : Fin m) :=
  ((Row.project k).times (2*width N)).plus
    (Row.scalar ((if s then 2 else -2) * width N - width N))

def propose (O : Subsets n → Bool) (τ σ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (t : Fin d → ℕ) (i : Axis I p r) :=
  (Row.linear univ (queryCell O τ σ i)
    (fun j => Spacings.interval (fun k => a (.inl k)) t (e j))).plus
    (Row.linear univ (queryFrame O τ c i)
      (fun j => offset (N p) s (a (.inr (e j)))))

lemma offset_eq (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (x : Vec m) (i : Axis I p r) :
    (offset (N p) s (a (.inr (e i)))).val x =
      Spacings.move e (side I p r s) (radius (N p)) (Spacings.split a x).2 i := by
  cases s <;> simp [offset,Spacings.move,Spacings.shift,Spacings.split,
    side,center,width_eq]

def firstBatch (a : Fin d ⊕ Fin d ≃ Fin m) :=
  Spacings.projection (fun k => a (.inl k))

lemma propose_eq (hm : matroid I) (ho : Agrees O I) (τ σ : Admissible I p r)
    (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (x : Vec m) (i : Axis I p r) :
    (propose O τ σ c e a s (orderedAt (firstBatch a) x) i).val x =
    (frame τ c).mulVec (proposal τ σ c e a (side I p r s) (radius (N p)) x) i := by
  rw [proposal,Function.comp_apply,Spacings.destination,place,Matrix.mulVec_add,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  simp only [propose,Row.val_plus,Row.val_linear,queryCell_eq hm ho,queryFrame_eq hm ho,
    offset_eq e a s x,firstBatch,Spacings.spacing_row,Pi.add_apply,Matrix.mulVec,dotProduct]
  rfl

end
end BasisSampling.Program.Minimize
