import CanonicalCounts
import MaximalOrder
import RepairProgram

/-! The three programs now have a fixed chain order, initial permutation,
precision, transition probabilities, step count and integer convention.
Only the choice of a stable frame and the enumeration order remain free.
This reduction retains the time and space conventions in the original goal. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open BitsDraw Rare
variable {Q R S : Type}

def Programs (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hm : matroid I) (hp : Promised I p) :=
  let r := chainOrder I p
  let τ := BitsDraw.ref I p r
  let hr := maximal_order hm hp
  ∃ (c : Choice I p r) (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let z := counted hm hp hr τ c hn hs
    let x := encode p
    let q := precise x
    Draw A (ask I) x false (z.approx q) (poly a b x.length) ∧
    Installed U P (ask I) x (z.table hm hp hr q xs hu hall) (costly a b K x.length)

theorem reduce_to_programs [Fintype Q] [Fintype R] [Fintype S]
    (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p), Programs A U P a b K I p hm hp) :
    Atlas500.GroupC.TCS2861 := by
  apply BitsDraw.reduce_to_data A U P a b K
  intro n hn I p hm hp
  obtain ⟨c,hc,hs,xs,hu,hall,hh⟩ := h n hn I p hm hp
  exact ⟨chainOrder I p,maximal_order hm hp,
    counted hm hp (maximal_order hm hp) (BitsDraw.ref I p _) c hc hs,xs,hu,hall,hh⟩

end Polar
end
end BasisSampling.Program
