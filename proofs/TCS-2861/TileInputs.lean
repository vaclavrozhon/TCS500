import FrameInputs

/-! Generating the inequalities of a rounded tile at any specified
coordinates of the ambient vector. A single tile uses one row per
free position and one for the support of the greedy basis. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def firstRows (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (j : Axis I p r) : Row d :=
  Row.linear univ (frameQ τ c j) (fun i => Row.project (e i))
def tileGaps (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r) (j : Axis I p r) : Row d :=
  Row.linear univ (changeQ σ τ j) (firstRows τ c e)
def tileCap (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r) : Row d :=
  (Row.scalar 1).minus (Row.linear univ
    (fun j => slackQ I p (pre σ.val j.val)) (tileGaps τ c e σ))
def tileData (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r) : RegionData d :=
  insert (tileCap τ c e σ) (univ.image (tileGaps τ c e σ))

variable (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r → Fin d)
    (σ : Admissible I p r)

lemma firstRows_val (x : Vec d) (i : Axis I p r) :
    (firstRows τ c e i).val x = (frame τ c).mulVec (x ∘ e) i := by
  simp [firstRows,Row.val_linear,Matrix.mulVec,dotProduct]

lemma tileGaps_val (x : Vec d) (j : Axis I p r) :
    (tileGaps τ c e σ j).val x =
      (transform σ τ).mulVec ((frame τ c).mulVec (x ∘ e)) j := by
  simp only [tileGaps,Row.val_linear,changeQ_eq,firstRows_val]
  rfl

lemma tileCap_val (x : Vec d) :
    (tileCap τ c e σ).val x =
      1 - cost σ ((transform σ τ).mulVec ((frame τ c).mulVec (x ∘ e))) := by
  simp [tileCap,Row.val_linear,tileGaps_val,cost]

theorem tile_correct (hm : matroid I) (hp : Promised I p) (x : Vec d) :
    x ∈ feasible (tileData τ c e σ) ↔ x ∘ e ∈ tiles τ (frame τ c) σ := by
  simp only [feasible,Set.mem_ofPred_eq,tileData,Finset.forall_mem_insert,
    Finset.forall_mem_image,Finset.mem_univ,forall_const,tileGaps_val,tileCap_val,
    tiles,Set.mem_preimage,membership hm hp,sub_nonneg,and_comm]

lemma tile_count : (tileData τ c e σ).card ≤ Fintype.card (Axis I p r) + 1 := by
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Finset.card_image_le.trans_eq Finset.card_univ) _

lemma within_box (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    {x : Vec d} (hx : x ∈ feasible (tileData τ c e σ)) (i : Axis I p r) :
    |x (e i)| ≤ 2 := by
  have hh := (tile_correct τ c e σ hm hp x).mp hx
  exact (shape hm hp hr τ c hn hs).bound (x ∘ e) hh.1 i

end Polar
end
end BasisSampling.Program
