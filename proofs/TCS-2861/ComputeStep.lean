import ProductSplit

/-! One executable dimension step. The two endpoint sums call the
lower-dimensional evaluator with a new constraint list and one more
factor of the selected height than the head-variable exponent. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

abbrev Routine (n : ℕ) := RegionData n → Factors n → ℚ
def atHeight (f : Routine n) (p : RegionData (n+1)) (k : ℕ) (b : Factors n) (u : Row n) :=
  f (face p u) (List.replicate (k+1) u ++ b) / ((k:ℚ)+1)

def heights (f : Routine n) (p : RegionData (n+1)) : Leaf n := fun k b =>
  (∑ u ∈ upper p, atHeight f p k b u) - ∑ u ∈ lower p, atHeight f p k b u

def compute : (n : ℕ) → Routine n
  | 0, p, a => if ∀ u ∈ p, 0 ≤ u.bias then (a.map Row.bias).prod else 0
  | n+1, p, a => expand (heights (compute n) p) a 0 []

noncomputable section
open scoped Classical
def Correct (f : Routine n) :=
  ∀ p : RegionData n, caged p → IsCompact (feasible p) →
    ∀ a : Factors n, (f p a:ℝ) = ∫ x in feasible p, product a x

variable {f : Routine n} {p : RegionData (n+1)}

lemma height_exact (hf : Correct f) (hp : caged p) (hc : IsCompact (feasible p))
    (k : ℕ) (b : Factors n) (u : Row n) :
    (atHeight f p k b u:ℝ) = ∫ y, boundaryTerm (feasible p) k (product b) u.val y := by
  have hh : IsCompact (feasible (face p u)) := by
    rw [face_eq]
    exact graph_compact hc u.affine
  rw [atHeight,Rat.cast_div,hf _ (face_caged hp u) hh,face_eq,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_one,←integral_div]
  unfold boundaryTerm
  rw [integral_indicator (graph_compact hc u.affine).measurableSet]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [product_repeat]
  ring

lemma heights_sum (hf : Correct f) (hp : caged p) (hc : IsCompact (feasible p))
    (k : ℕ) (b : Factors n) (s : RegionData n) :
    ((∑ u ∈ s, atHeight f p k b u : ℚ):ℝ) =
      ∫ y, ∑ g ∈ functions s, boundaryTerm (feasible p) k (product b) g y := by
  rw [Rat.cast_sum,integral_finsetSum (functions s) fun g hg =>
    boundary_integrable hc (product_poly b) (all_aff s g hg) k,functions,
    Finset.sum_image Row.val_injective.injOn]
  exact Finset.sum_congr rfl fun u _ => height_exact hf hp hc k b u

theorem heights_exact (hf : Correct f) (hp : caged p) (hc : IsCompact (feasible p))
    (k : ℕ) (b : Factors n) :
    (heights f p k b:ℝ) = ∫ x in feasible p, powerTerm k (product b) x := by
  have e := computed_endpoints p hp
  have he (t : ℝ) (y : Vec n) : powerTerm k (product b) (put t y) = t^k * product b y := by
    have h : tail (put t y) = y := funext (fun i => put_succ _ _ _)
    rw [powerTerm,h,put_zero]
  rw [heights,Rat.cast_sub,heights_sum hf hp hc,heights_sum hf hp hc,
    ←integral_sub
      (integrable_finsetSum _ fun g hg => boundary_integrable hc (product_poly b) (e.affR g hg) k)
      (integrable_finsetSum _ fun g hg => boundary_integrable hc (product_poly b) (e.affL g hg) k),
    fubini_head hc (Expanded.term k (product_poly b)).cont]
  simp_rw [he]
  apply integral_congr_ae
  filter_upwards [ae_distinct _ e.affL,ae_distinct _ e.affR] with y hL hR
  exact (fiber_moment e k (product b) hL hR).symm

end
end Compute
end BasisSampling.Geometry.Exact
