import CoreCut

/-! Conductance for the uniform cube proposal on a finite tiling.
The positive and negative directions have equal probability. Mass
lost to a proposal outside the body stays in the source tile. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {α : Type} {K : α → Set (Space ι)} {r : ℝ} {c : Space ι}
open Atlas500.GroupC
variable [Fintype α] {μ : α → ℝ} {d : ℝ} {H : Set (Space ι)}

structure Partition (K : α → Set (Space ι)) (H : Set (Space ι)) (μ : α → ℝ)
    : Prop extends Tiles K where
  cover : H = unionOf K Finset.univ
  contract : ∀ i, Convex ℝ (K i)
  origin : ∀ i, 0 ∈ K i
  weights : ∀ i, vol (K i) = μ i * vol H

def cubeFlow (H : Set (Space ι)) (K : α → Set (Space ι)) (μ : α → ℝ) (d : ℝ) :=
  completed μ (joint K (center ι d) (radius d)) (2*vol H*cubeVol ι (radius d))

omit [Fintype ι] in
lemma halves (K : α → Set (Space ι)) (S : Finset α) :
    unionOf K Finset.univ = unionOf K S ∪ unionOf K Sᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    by_cases h : i ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,hi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_compl.mpr h,hi⟩)
  · rintro (h|h) <;> obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h <;>
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩

lemma Partition.mass (h : Partition K H μ) (S : Finset α) :
    vol (unionOf K S) = (∑ i ∈ S, μ i) * vol H := by
  rw [h.toTiles.vol_union,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h.weights i

theorem cube_conductance (p : law μ) (pos : ∀ i, 0 < μ i) (h : Shape H)
    (ht : Partition K H μ) (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d) :
    Walk.Flow μ (cubeFlow H K μ d) (conduct d) := by
  have hw := cube_pos ι (radius_pos hd)
  have hh := h.positive
  obtain ⟨_,_,_,_,_,h₀,h₁,_⟩ := constants hd hk
  unfold cubeFlow
  apply complete_flow p pos (by positivity) h₀ h₁ _ (joint_symm _ _ _)
  · intro i
    refine (ht.toTiles.row_bound _ (radius_pos hd).le i).trans_eq ?_
    rw [ht.weights]
    ring
  · intro S hm
    have hu := ht.mass S
    have hv := ht.mass Sᶜ
    have he := Finset.sum_add_sum_compl S μ
    rw [p.2] at he
    have ha : vol H = vol (unionOf K S) + vol (unionOf K Sᶜ) := by
      rw [hu,hv,←add_mul,he,one_mul]
    have hb : vol (unionOf K S) ≤ vol (unionOf K Sᶜ) := by
      rw [hu,hv]
      exact mul_le_mul_of_nonneg_right (by linarith) hh.le
    obtain ⟨hl,hh'⟩ := factor_bounds hd
    have core := cut_estimate h hd hk (ht.toTiles.closed_union S) (ht.toTiles.closed_union Sᶜ)
      (ht.cover.trans (halves K S)) ha hb (shrink_region ht.contract ht.origin hl hh' S)
      (shrink_region ht.contract ht.origin hl hh' Sᶜ)
    rw [ht.toTiles.cross]
    refine le_trans (le_of_eq ?_) core
    rw [hu]
    ring
  · exact fun _ _ => add_nonneg measureReal_nonneg measureReal_nonneg

end
end BasisSampling.Geometry
