import ProposalRows

/-! The second batch compares the scores of the ground elements.
Sorting by descending rank inside each block identifies the candidate
tile. A final affine inequality tests membership. -/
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

def scoreRow (τ : Admissible I p r) (v : Axis I p r → Row m) (i : Fin n) : Row m :=
  Row.linear univ (fun j => if i ∈ pre τ.val j.val then 1 else 0) v

def valueOf (v : Axis I p r → Row m) (x : Vec m) : Polar.Vector I p r :=
  fun i => (v i).val x

lemma scoreRow_eq (τ : Admissible I p r) (v : Axis I p r → Row m)
    (x : Vec m) (i : Fin n) :
    (scoreRow τ v i).val x = Polar.score τ (valueOf v x) i := by
  simp [scoreRow,Row.val_linear,Polar.score,valueOf,apply_ite Rat.cast,ite_mul]

def orderedTile (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n)
    (t : Fin n → ℕ) :=
  sortKey hm ho p r (fun i => OrderDual.toDual (t i))

lemma tile_order (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (v : Axis I p r → Row m) (x : Vec m) :
    let σ := orderedTile hm ho p r (orderedAt (scoreRow τ v) x)
    ∀ j, 0 ≤ (transform σ τ).mulVec (valueOf v x) j := by
  intro σ
  rw [coordinates hm hp]
  apply sorted_gaps hm ho hp
  intro i j h
  rw [←scoreRow_eq,←scoreRow_eq]
  exact (ranks_le _ _ _ _).mp h

def cap (O : Subsets n → Bool) (τ σ : Admissible I p r) (v : Axis I p r → Row m) :=
  (Row.scalar 1).minus (Row.linear univ (fun j => querySlack O p (pre σ.val j.val))
    (fun j => Row.linear univ (changeQ σ τ j) v))

lemma cap_eq (hm : matroid I) (ho : Agrees O I) (τ σ : Admissible I p r)
    (v : Axis I p r → Row m) (x : Vec m) :
    (cap O τ σ v).val x = 1 - Polar.cost σ ((transform σ τ).mulVec (valueOf v x)) := by
  simp [cap,Row.val_linear,querySlack_eq hm ho,Polar.cost,Matrix.mulVec,dotProduct,valueOf]

def selectTree (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) :=
  compareRows (scoreRow τ v) fun t =>
    let σ := orderedTile hm ho p r t
    Plan.ask (cap O τ σ v) (.leaf σ) (.leaf i)

lemma select_depth (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (v : Axis I p r → Row m) :
    (selectTree hm ho τ i v).depth ≤ 1 + n*n := by
  conv_rhs => rw [←Fintype.card_fin n]
  unfold selectTree
  apply compare_depth
  intro a
  exact le_rfl

end
end BasisSampling.Program.Minimize
