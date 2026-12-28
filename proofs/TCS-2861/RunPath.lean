import GridAdvance

/-! No continuous set or decision tree occurs in the specification
of the next deterministic operation. Only the finite evaluator on
the actual digits, computed from the oracle, is needed. -/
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
open BitsDraw Rare _root_.BasisSampling.Program.Stream
variable {k a b : ℕ} {Q R S : Type}

def dimension (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  (free I p r).card

def enumeration (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Axis I p r ≃ Fin (dimension I p r) :=
  ((free I p r).orderIsoOfFin rfl).toEquiv.symm

abbrev widthOf (p : Fin n → ℚ) (d : ℕ) :=
  (2*d+1+1)*stepsNeeded p (precise (encode p))

def runPath (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d)
    (h : widthOf p d ≤ capacity k (encode p).length)
    (l : ℕ) (x : Prefix (capacity k (encode p).length) l) :=
  successive (stepAt hm ho τ c e) (ref I p r) (stepsNeeded p (precise (encode p)))
    (fun i => x (Fin.castLE h i))

lemma runPath_ok (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hc : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (h : widthOf p d ≤ capacity k (encode p).length)
    (l : ℕ) (x : Prefix (capacity k (encode p).length) l) :
    ((explicitRule hm ho hp τ c hc e).plan.reserve h).probe x =
      runPath hm ho τ c e h l x := by
  exact (reserve_probe (explicitRule hm ho hp τ c hc e).plan h x).trans
    (path_probe hm ho hp τ c hc e _)

lemma runPath_advance {F : Block 3 Q} (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hc : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) (h : widthOf p d ≤ capacity k (encode p).length)
    (hf : Advances F (runPath hm ho τ c e h) a b) :
    Continues F ((explicitRule hm ho hp τ c hc e).plan.reserve h) a b :=
  suffices_advance _ _ (runPath_ok hm ho hp τ c hc e h) hf
end
end BasisSampling.Program.Minimize
