import ExpectedStage
import GridRefine

/-! Conditional expected cost at a fixed future level. At level k,
the price covers the work needed after an inconclusive test, including
the next comparison. Costs are charged on all ambiguous prefixes,
even if an earlier test would already have produced an answer. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open scoped Classical
variable {α : Type} {k : ℕ}

abbrev Prefix (n k : ℕ) := Grid n (2^k)
def stagePrice (m d k : ℕ) := ((m+k+1:ℕ):ℝ)^d

def later (t : Plan n α) (m d : ℕ) : (l k : ℕ) → Prefix n k → ℝ
  | 0,k,i => if t.probe i = none then stagePrice m d k else 0
  | l+1,k,i => nextMean (t.later m d l (k+1)) i

lemma later_nn (t : Plan n α) (m d l : ℕ) (i : Prefix n k) :
    0 ≤ t.later m d l k i := by
  induction l generalizing k with
  | zero =>
    rw [later]
    split
    · unfold stagePrice; positivity
    · exact le_rfl
  | succ l ih =>
    rw [later]
    change 0 ≤ (∑ r : Grid n 2, t.later m d l (k+1) (child i r)) / ((2:ℕ):ℝ)^n
    exact div_nonneg (Finset.sum_nonneg fun r _ => ih (k:=k+1) (child i r)) (by positivity)

lemma later_mean (t : Plan n α) (m d l k : ℕ) :
    mean (t.later m d l k) = t.charge m d (l+k) := by
  induction l generalizing k with
  | zero =>
    rw [zero_add]
    have he : t.later m d 0 k = fun i : Prefix n k =>
        if t.probe i = none then stagePrice m d k else 0 := by funext i; rw [later]
    rw [he,mean,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,charge,delay,pending,stagePrice]
    ring
  | succ l ih =>
    have he : t.later m d (l+1) k = nextMean (b:=2^k) (t.later m d l (k+1)) := by
      funext i; rw [later]
    rw [he]
    have hn := mean_next (n:=n) (b:=2^k) (t.later m d l (k+1))
    exact hn.trans ((ih (k+1)).trans (by rw [show l+(k+1) = l+1+k by omega]))

lemma later_le (t : Plan n α) (m d l : ℕ) (i : Prefix n k) :
    t.later m d l k i ≤ ((2^k:ℕ):ℝ)^n * t.charge m d (l+k) := by
  rw [←later_mean t m d l k,mean,mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f:=t.later m d l k) (fun j _ => later_nn t m d l j)
    (Finset.mem_univ _)

lemma later_summable (t : Plan n α) (m d : ℕ) (i : Prefix n k) :
    Summable fun l => t.later m d l k i :=
  Summable.of_nonneg_of_le (fun _ => later_nn _ _ _ _ _) (fun _ => later_le _ _ _ _ _)
    (((summable_nat_add_iff k).mpr (summable_charge t m d)).mul_left _)

def future (t : Plan n α) (m d k : ℕ) (i : Prefix n k) := ∑' l, t.later m d l k i

lemma future_nn (t : Plan n α) (m d : ℕ) (i : Prefix n k) :
    0 ≤ t.future m d k i :=
  tsum_nonneg fun l => later_nn t m d l i

end Plan
end
end Binary
end BasisSampling.Geometry.Exact
