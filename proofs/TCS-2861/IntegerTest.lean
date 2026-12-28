import IntegerFrame

/-! Clearing denominators commutes with replacing a single column
if its original factor is used on the replacement as well. This
gives one positive scale factor for the entire subset objective. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def replaced (O : Subsets n → Bool) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (S : Subsets n) : ZMat I p r :=
  (intFrame τ c).updateCol j (fun i => rayZ τ S i * factorAt O c j)

def testZ (O : Subsets n → Bool) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (s : ℤ) (S : Subsets n) : ℤ :=
  2 * |detZ (intFrame τ c)| * slackZ O p S -
    s * (Program.denom p:ℤ) * detZ (replaced O τ c j S)

lemma intFrame_det (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r) :
    ((intFrame τ c).det:ℝ) = (frame τ c).det * factors O c :=
  det_scaled _ _ _ _ (intFrame_eq hm ho hp hr τ c)

lemma replaced_det (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (S : Subsets n) :
    ((replaced O τ c j S).det:ℝ) = cofactor (frame τ c) j (ray τ S) * factors O c := by
  rw [cofactor_value]
  apply det_scaled
  intro i k
  rw [replaced,Matrix.updateCol_apply,Matrix.updateCol_apply]
  by_cases h : k = j
  · subst k
    simp only [if_true,Int.cast_mul,rayZ_eq]
  · rw [if_neg h,if_neg h]
    exact intFrame_eq hm ho hp hr _ _ _ _

lemma testZ_eq (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (s : ℤ) (S : Subsets n) :
    (testZ O τ c j s S:ℝ) =
      ((Program.denom p:ℝ) * factors O c) * testValue τ (frame τ c) j (s:ℝ) S := by
  rw [testZ,detZ_eq,detZ_eq,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_abs,intFrame_det hm ho hp hr,
    abs_mul,abs_of_pos (factors_pos hm ho hp hr c),slackZ_eq hm ho,Int.cast_mul,
    replaced_det hm ho hp hr,Int.cast_mul,Int.cast_natCast,testValue]
  push_cast
  ring

end
end BasisSampling.Program.Minimize
