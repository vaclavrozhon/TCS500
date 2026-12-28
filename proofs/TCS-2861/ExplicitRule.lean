import ScoreRows

/-! A concrete directional proposal. The first list of comparisons
sorts the uniform coordinates. The second sorts scores associated to
the ground elements. The final inequality accepts the resulting tile
or rejects the proposal. This holds pointwise even on boundaries. -/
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

lemma select_ok (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ i : Admissible I p r) (V : Square I p r) (v : Axis I p r → Row m)
    (x : Vec m) (y : Polar.Vector I p r) (he : valueOf v x = V.mulVec y) :
    Spacings.Select (tiles τ V) i y ((selectTree hm ho τ i v).answer x) := by
  let σ := orderedTile hm ho p r (orderedAt (scoreRow τ v) x)
  have hc : ∀ j, 0 ≤ (transform σ τ).mulVec (V.mulVec y) j := by
    rw [←he]
    exact tile_order hm ho hp τ v x
  rw [selectTree,compare_answer]
  change Spacings.Select (tiles τ V) i y
    ((Plan.ask (cap O τ σ v) (.leaf σ) (.leaf i)).answer x)
  rw [Plan.answer,cap_eq hm ho,he]
  split
  · rename_i h
    have hh : V.mulVec y ∈ cell σ τ :=
      (membership hm hp σ τ _).mpr ⟨hc,sub_nonneg.mp h⟩
    exact ⟨fun _ => hh,fun _ _ => hh⟩
  · rename_i h
    refine ⟨fun e => (e rfl).elim,fun j hj => ?_⟩
    have hh : V.mulVec y ∈ cell σ τ :=
      ⟨(show V.mulVec y ∈ cell j τ from hj).1,hc⟩
    exact (h (sub_nonneg.mpr (((membership hm hp σ τ _).mp hh).2))).elim

def directionTree (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (s : Bool) :=
  compareRows (firstBatch a) (fun t => selectTree hm ho τ i (propose O τ i c e a s t))

lemma direction_depth (hm : matroid I) (ho : Agrees O I) (τ i : Admissible I p r)
    (c : Choice I p r) (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (s : Bool) :
    (directionTree hm ho τ i c e a s).depth ≤ 1 + n*n + d*d := by
  unfold directionTree
  conv_rhs => rhs; rw [←Fintype.card_fin d]
  exact compare_depth _ _ (fun t => select_depth hm ho _ _ _)

def explicitRule (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (hd : (frame τ c).det ≠ 0)
    (e : Axis I p r ≃ Fin d) : Rule τ c e where
  tree i s := directionTree hm ho τ i c e (twin d) s
  depth i s := (direction_depth hm ho _ _ _ _ _ _).trans (by
    unfold comparisonsNeeded; gcongr <;> omega)
  select i s x := by
    rw [directionTree,compare_answer]
    exact select_ok hm ho hp τ i (frame τ c) _ x _ (funext (propose_eq hm ho τ i c hd e _ s x))

end
end BasisSampling.Program.Minimize
