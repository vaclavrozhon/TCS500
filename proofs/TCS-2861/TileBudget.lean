import TileInputs

/-! Explicit polynomial budgets for the coefficients of a tile.
The axis count can be replaced by the single input parameter N. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def firstBudget (m : ℕ) := m*(rowBudget m+0+1)
def gapBudget (m : ℕ) := m*(0+firstBudget m+1)
def tileBudget (m : ℕ) := gapBudget m + (m*(rowBudget m+gapBudget m+1)+1)

variable (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r → Fin d) (σ : Admissible I p r)
include hm hp

lemma firstRows_size (i : Axis I p r) :
    (firstRows τ c e i).Bounded (firstBudget (N p)) := by
  refine (Row.linear_bits _ _ _ (fun j _ => frameQ_bits hm hp τ c i j)
    (fun j _ => Row.project_bits (e j))).mono ?_
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (axis_size I p r)

lemma gap_size (i : Axis I p r) :
    (tileGaps τ c e σ i).Bounded (gapBudget (N p)) := by
  refine (Row.linear_bits _ _ _ (fun j _ => changeQ_bits hm hp σ τ i j)
    (fun j _ => firstRows_size hm hp τ c e j)).mono ?_
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (axis_size I p r)

theorem tile_size : RowsAt (tileBudget (N p)) (tileData τ c e σ) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · have hh := Row.linear_bits univ (fun j : Axis I p r => slackQ I p (pre σ.val j.val))
      (tileGaps τ c e σ) (fun j _ => slackQ_bits I p _)
      (fun j _ => gap_size hm hp τ c e σ j)
    rw [card_univ] at hh
    have hw := Nat.mul_le_mul_right (rowBudget (N p)+gapBudget (N p)+1) (axis_size I p r)
    exact ((Row.Bounded.scalar (Fits.one 0)).minus hh).mono (by unfold tileBudget; omega)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    exact (gap_size hm hp τ c e σ j).mono (Nat.le_add_right _ _)

end Polar
end
end BasisSampling.Program
