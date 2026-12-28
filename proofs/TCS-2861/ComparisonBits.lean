import ProposalBits

/-! A bound for the two batches of comparisons and the final
membership inequality. In particular no coefficient from the
previous step is carried into the next step. -/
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

def valueBits (k : ℕ) := k*(0+moveBits k+1)
def capBits (k : ℕ) := k*(rowBudget k+valueBits k+1)+1
def testBits (k : ℕ) := 1 + (valueBits k+valueBits k+1) + capBits k

variable {v : Axis I p r → Row m}

lemma score_bits (τ : Admissible I p r) (hv : ∀ j, (v j).Bounded (moveBits (N p)))
    (i : Fin n) : (scoreRow τ v i).Bounded (valueBits (N p)) := by
  refine (Row.linear_bits (a:=0) _ _ _ (fun j _ => ?_) (fun j _ => hv j)).mono ?_
  · split <;> first | exact Fits.one 0 | exact Fits.zero 0
  · rw [card_univ]
    exact Nat.mul_le_mul_right _ (axis_size I p r)

lemma cap_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (hv : ∀ j, (v j).Bounded (moveBits (N p))) :
    (cap O τ σ v).Bounded (capBits (N p)) := by
  have hh (i : Axis I p r) :
      (Row.linear univ (changeQ σ τ i) v).Bounded (valueBits (N p)) := by
    refine (Row.linear_bits _ _ _ (fun j _ => changeQ_bits hm hp σ τ i j)
      (fun j _ => hv j)).mono ?_
    rw [card_univ]
    exact Nat.mul_le_mul_right _ (axis_size I p r)
  have hl := Row.linear_bits univ (fun j : Axis I p r => querySlack O p (pre σ.val j.val))
    (fun j => Row.linear univ (changeQ σ τ j) v) (fun j _ => slack_bits hm ho p _)
    (fun j _ => hh j)
  refine ((Row.Bounded.scalar (Fits.one 0)).minus hl).mono ?_
  rw [card_univ,zero_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (axis_size I p r)) _

theorem tests_bits (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ σ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    (s : Bool) (t : Fin d → ℕ) :
    let y := propose O τ σ c e a s t
    (∀ i, (difference (firstBatch a) i).Bounded (testBits (N p))) ∧
    (∀ i, (difference (scoreRow τ y) i).Bounded (testBits (N p))) ∧
    (∀ z, (cap O τ z y).Bounded (testBits (N p))) := by
  intro y
  have hy : ∀ i, (y i).Bounded (moveBits (N p)) :=
    propose_bits hm ho hp τ σ c e a s t
  refine ⟨fun i => ?_,fun i => ?_,fun z => ?_⟩
  · exact ((Row.project_bits _).minus (Row.project_bits _)).mono (by unfold testBits; omega)
  · exact ((score_bits τ hy i.2).minus (score_bits τ hy i.1)).mono (by unfold testBits; omega)
  · exact (cap_bits hm ho hp τ z hy).mono (by unfold testBits; omega)
end
end BasisSampling.Program.Minimize
