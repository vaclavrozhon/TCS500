import PolynomialClock

/-! The grid resolution threshold of the entire walk is bounded
by a polynomial in the actual input length. A polynomial cost for
one refinement therefore gives an expected polynomial clock. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Polar Rare
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma steps_le (p : Fin n → ℚ) :
    stepsNeeded p (precise (encode p)) ≤ walkLength (encode p).length := by
  have hn := input_scale p
  unfold stepsNeeded precise inverseGap walkLength
  gcongr

lemma threshold_le {d : ℕ} (e : Axis I p r ≃ Fin d) {α : Type}
    (t : Plan ((2*d+2)*stepsNeeded p (precise (encode p))) α)
    (ht : t.depth ≤ (comparisonsNeeded n d+2)*stepsNeeded p (precise (encode p))) :
    t.threshold ≤ work (encode p).length := by
  have hd : d ≤ 2*((encode p).length+2) := by
    have hu := (axis_size I p r).trans (input_scale p)
    simpa only [Fintype.card_congr e,Fintype.card_fin] using hu
  have hn := dimension_le p
  have hw := steps_le p
  unfold threshold
  refine (Nat.add_le_add_right ht _).trans ?_
  unfold work comparisonsNeeded
  dsimp only
  gcongr

lemma factor_nn (d : ℕ) : 0 ≤ priceFactor d := by
  unfold priceFactor
  exact add_nonneg zero_le_one (tsum_nonneg fun l => by unfold momentPrice; positivity)

def upper (a b c L : ℕ) :=
  2*poly a b L + 2 + (a+1)*((L+work L+1)^(b+1+1)*c)

lemma upper_bound (a b c : ℕ) : Bounded (upper a b c) := by
  have h := (Bounded.arg.add work_bound).add (.const 1)
  exact ((((Bounded.const 2).mul (.clock a b)).add (.const 2))).add
    ((Bounded.const (a+1)).mul ((h.pow (b+1+1)).mul (.const c)))

theorem price_uniform (a b : ℕ) : ∃ A B, ∀ {m : ℕ} {α : Type} (t : Plan m α)
    (L s : ℕ), t.threshold ≤ work L → s ≤ poly a b L →
    priceTree t L (b+1) s ((a:ℝ)+1) ≤ (poly A B L : ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (priceFactor (b+1))
  obtain ⟨A,B,h⟩ := (upper_bound a b c).majorant
  refine ⟨A,B,fun t L s ht hs => le_trans ?_ (Nat.cast_le.mpr (h L))⟩
  have hn := factor_nn (b+1)
  unfold priceTree upper
  push_cast
  gcongr

end Stream
end
end BasisSampling.Program
