import ConditionalCost
import LeafPayoff

/-! The future budget satisfies the one-step accounting equation
at every inconclusive prefix. Its initial value is bounded by the
polynomial expectation from the counting argument. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section
namespace Plan
open scoped Classical
variable {α : Type} {k : ℕ}

lemma future_split (t : Plan n α) (m d : ℕ) (i : Prefix n k) (h : t.probe i = none) :
    t.future m d k i = stagePrice m d k + nextMean (b:=2^k) (t.future m d (k+1)) i := by
  rw [future,(later_summable t m d i).tsum_eq_zero_add,later,if_pos h]
  congr 1
  let f (r : Grid n 2) (l : ℕ) := t.later m d l (k+1) (child i r)
  have he (l) : t.later m d (l+1) k i = (∑ r, f r l)/((2:ℕ):ℝ)^n := by
    rw [later]
    rfl
  have hs : ∀ r ∈ Finset.univ, Summable (f r) :=
    fun r _ => later_summable t m d (k:=k+1) (child i r)
  simp_rw [he]
  rw [tsum_div_const,Summable.tsum_finsetSum hs]
  rfl

lemma future_initial (t : Plan n α) (m d : ℕ) :
    t.future m d 0 (start n) ≤ ((m+t.threshold+1:ℕ):ℝ)^(d+1) * priceFactor d := by
  refine le_trans ?_ (expected_bound t m d)
  apply (later_summable t m d (k:=0) (start n)).tsum_le_tsum _ (summable_charge t m d)
  intro l
  have hh := later_le t m d l (k:=0) (start n)
  simpa using hh

lemma mean_add (f g : Grid n b → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean,Finset.sum_add_distrib,add_div]

lemma mean_times (c : ℝ) (g : Grid n b → ℝ) :
    mean (fun i => c * g i) = c * mean g := by
  simp only [mean,←Finset.mul_sum,mul_div_assoc]

lemma mean_plus (hb : 0 < b) (c : ℝ) (g : Grid n b → ℝ) :
    mean (fun i => c + g i) = c + mean g :=
  (mean_add (fun _ => c) g).trans (congrArg (· + mean g) (mean_constant hb _))

variable [Fintype α]
def account (t : Plan n α) (m d : ℕ) (a : ℝ) (g : α → ℝ) (k : ℕ) (i : Prefix n k) :=
  a * t.future m d k i + t.payoff g i

lemma account_split (t : Plan n α) (m d : ℕ) (a : ℝ) (g : α → ℝ) (i : Prefix n k)
    (h : t.probe i = none) :
    t.account m d a g k i =
    a*stagePrice m d k + mean (fun r : Grid n 2 => t.account m d a g (k+1) (child i r)) := by
  rw [account,future_split _ _ _ _ h,payoff_split (Nat.two_pow_pos k)]
  unfold account
  rw [mean_add,mean_times,mul_add,add_assoc]
  rfl

lemma account_done (t : Plan n α) (m d : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (g : α → ℝ) (i : Prefix n k) (w : α) (h : t.probe i = some w) :
    g w ≤ t.account m d a g k i := by
  rw [account,payoff_done (Nat.two_pow_pos k) _ _ _ w h]
  exact le_add_of_nonneg_left (mul_nonneg ha (future_nn t m d i))

end Plan
end
end Binary
end BasisSampling.Geometry.Exact
