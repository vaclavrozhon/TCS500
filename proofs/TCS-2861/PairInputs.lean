import CubeInputs

/-! A pair of rounded tiles and the proposal constraints.
The two copies of the axes are numbered by an arbitrary bijection.
Their total dimension is twice the number of free positions. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

variable (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ⊕ Axis I p r ≃ Fin d) (σ υ : Admissible I p r)

def pairData :=
  (tileData τ c (e ∘ Sum.inl) σ ∪ tileData τ c (e ∘ Sum.inr) υ) ∪
    proposalData (N p) (e ∘ Sum.inl) (e ∘ Sum.inr)

def pairBudget (m : ℕ) := tileBudget m + (13+2*m)

lemma pair_count : (pairData τ c e σ υ).card ≤ 4 * Fintype.card (Axis I p r) + 2 := by
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (Finset.card_union_le _ _)
    (proposal_count (N p) (e ∘ Sum.inl) (e ∘ Sum.inr))).trans
  have h := tile_count τ c (e ∘ Sum.inl) σ
  have g := tile_count τ c (e ∘ Sum.inr) υ
  omega

lemma pair_size (hm : matroid I) (hp : Promised I p) :
    RowsAt (pairBudget (N p)) (pairData τ c e σ υ) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h|h
  · rcases Finset.mem_union.mp h with hl|hr
    · exact (tile_size hm hp τ c (e ∘ Sum.inl) σ u hl).mono (Nat.le_add_right _ _)
    · exact (tile_size hm hp τ c (e ∘ Sum.inr) υ u hr).mono (Nat.le_add_right _ _)
  · exact (proposal_size (N p) (e ∘ Sum.inl) (e ∘ Sum.inr) u h).mono (Nat.le_add_left _ _)

lemma merge_rows (p q : RegionData d) (x : Vec d) :
    x ∈ feasible (p ∪ q) ↔ x ∈ feasible p ∧ x ∈ feasible q :=
  Finset.forall_mem_union

lemma pair_correct (hm : matroid I) (hp : Promised I p) (x : Vec d) :
    x ∈ feasible (pairData τ c e σ υ) ↔
      x ∘ e ∈ pullPairs (tiles τ (frame τ c) σ) (tiles τ (frame τ c) υ)
        (center _ (N p)) (radius (N p)) := by
  rw [pairData,merge_rows,merge_rows,tile_correct _ _ _ _ hm hp,
    tile_correct _ _ _ _ hm hp,proposal_exact]
  rfl

lemma pair_caged (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    caged (pairData τ c e σ υ) := by
  intro x hx j
  rw [pairData,merge_rows,merge_rows] at hx
  obtain ⟨i,rfl⟩ := e.surjective j
  rcases i with i|i
  · exact within_box τ c (e ∘ Sum.inl) σ hm hp hr hn hs hx.1.1 i
  · exact within_box τ c (e ∘ Sum.inr) υ hm hp hr hn hs hx.1.2 i

def pairQ := volumeOf (pairData τ c e σ υ)

theorem pairQ_eq (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) :
    (pairQ τ c e σ υ:ℝ) = transfer (tiles τ (frame τ c) σ) (tiles τ (frame τ c) υ)
      (center _ (N p)) (radius (N p)) := by
  have ht := tiling hm hp hr τ hn
  obtain ⟨h,h'⟩ := pull_volume (ht.compact σ) (ht.compact υ) (center _ (N p)) (radius (N p))
  exact (volume_renumber e _ (pair_caged τ c e σ υ hm hp hr hn hs) h
    (pair_correct τ c e σ υ hm hp)).trans h'

def pairBits (k m : ℕ) := 2^((2*k+(4*k+2)+4)*(2*k+1))*(pairBudget m+1)

theorem pairQ_size (hm : matroid I) (hp : Promised I p) :
    Fits (pairBits (Fintype.card (Axis I p r)) (N p)) (pairQ τ c e σ υ) := by
  have he := (Fintype.card_congr e).trans (Fintype.card_fin d)
  rw [Fintype.card_sum,←two_mul] at he
  have hh := volume_bits _ (pair_count τ c e σ υ) (pair_size τ c e σ υ hm hp)
  unfold pairBits
  rw [he]
  exact hh

end Polar
end
end BasisSampling.Program
