import RationalVolume

/-! The cell membership test gives a short system of rational
inequalities. No enumeration of greedy bases is needed for a cell. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

lemma Aff.sum (s : Finset κ) (f : κ → Form ι) (h : ∀ i ∈ s, Aff (f i)) :
    Aff (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma row [Fintype ι] (M : Matrix ι ι ℝ) (hm : ∀ i j, RatVal (M i j)) (i : ι) :
    Aff (fun x => M.mulVec x i) :=
  Aff.sum Finset.univ (fun j x => M i j * x j) fun j _ => .mul (hm i j) (.proj j)

end Exact
end
end BasisSampling.Geometry

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry Geometry.Exact

lemma slack_rat (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    RatVal (slack I p S) :=
  (RatVal.nat _).sub (RatVal.sum S _ (fun i _ => ⟨p i,rfl⟩))

lemma trans_rat (σ τ : Admissible I p r) (i j : Axis I p r) :
    RatVal (transform σ τ i j) := by
  rw [←int_map]
  change RatVal ((intTransform σ τ i j : ℤ) : ℝ)
  exact ⟨(intTransform σ τ i j:ℤ),by simp⟩

lemma frame_rat (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    RatVal (frame τ c i j) := by
  change RatVal (cellMap (c j).1 τ i (c j).2)
  rw [cellMap,Matrix.mul_diagonal,length]
  exact (trans_rat _ _ _ _).mul (slack_rat _ _ _).inv

lemma rational_cell (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r) :
    Region (cell σ τ) := by
  let M := transform σ τ
  let H := ⋂ j, {x | 0 ≤ M.mulVec x j}
  let T := {x | 0 ≤ 1 - cost σ (M.mulVec x)}
  have he : cell σ τ = H ∩ T := by
    ext x
    simp [H,T,sub_nonneg,M,membership hm hp]
  rw [he]
  have hr := Exact.row M (trans_rat σ τ)
  refine (Region.all (fun j => Region.half (hr j))).inter (Region.half ?_)
  exact (Aff.const .one).sub (Aff.sum univ
    (fun j x => slack I p (pre σ.val j.val) * M.mulVec x j)
    fun j _ => .mul (slack_rat _ _ _) (hr j))

theorem rational_tile (hm : matroid I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (σ : Admissible I p r) :
    Region (tiles τ (frame τ c) σ) :=
  (rational_cell hm hp σ τ).preimage _ (Exact.row _ (frame_rat τ c))

lemma rational_weight (I : Subsets n → Prop) (p : Fin n → ℚ) (r σ : Order n) :
    RatVal (weight I p r σ) := by
  unfold weight
  split
  · exact RatVal.prod _ _ fun k _ => (slack_rat _ _ _).inv
  · exact .zero

lemma rational_stationary (σ : Admissible I p r) : RatVal (stationary I p r σ) :=
  (rational_weight _ _ _ _).div (RatVal.sum _ _ fun _ _ => rational_weight _ _ _ _)

lemma rational_size (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0) :
    RatVal (vol (rounded τ (frame τ c))) := by
  have ht := tiling hm hp hr τ hn
  rw [ht.cover,ht.toTiles.vol_union]
  exact RatVal.sum _ _ fun σ _ => volume_rational (rational_tile hm hp τ c σ) (ht.compact _)

end Polar
end
end BasisSampling.Program
