import ReaderBits

/-! No lookahead is needed for initialization. Every positive-length
walk first asks whether to stay put. Before any bits have been read,
both answers are possible, even in dimension zero. -/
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
open BitsDraw Rare

lemma half_unread (x : Grid (m+1) 1) : Plan.half x = none := by
  have hx : ∀ i, (x i).val = 0 := fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (x i).isLt)
  unfold Plan.half test
  apply if_pos
  norm_num [ambiguous,variation,Binary.score,Row.minus,Row.plus,Row.times,Row.scalar,Row.project,hx,
    apply_ite abs]

lemma first_unread (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (i : Admissible I p r)
    (l : ℕ) (hl : 0 < l) (x : Grid ((2*d+1+1)*l) 1) :
    successive (stepAt hm ho τ c e) i l x = none := by
  cases l with
  | zero => omega
  | succ l =>
    simp only [successive,stepAt,half_unread,Option.bind_none]
    cases successive (stepAt hm ho τ c e) i l _ <;> rfl

theorem plan_unread (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) :
    (explicitRule hm ho hp τ c hd e).plan.probe (Plan.start _) = none := by
  rw [path_probe]
  exact first_unread hm ho τ c e _ _ (by unfold stepsNeeded inverseGap N; positivity) _
end
end BasisSampling.Program.Minimize
