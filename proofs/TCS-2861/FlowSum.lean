import Crossing

/-! Adding directed flows across a union of cells. Equalities
hold exactly for compact cells whose intersections are null. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {α : Type} {K : α → Set (Space ι)} {r : ℝ} {c : Space ι}

def unionOf (K : α → Set (Space ι)) (S : Finset α) := ⋃ i ∈ S, K i

structure Tiles (K : α → Set (Space ι)) : Prop where
  compact : ∀ i, IsCompact (K i)
  separate : ∀ ⦃i j⦄, i ≠ j → AEDisjoint volume (K i) (K j)

lemma Tiles.closed_union (h : Tiles K) (S : Finset α) : IsCompact (unionOf K S) :=
  Finset.isCompact_biUnion S fun i _ => h.compact i

lemma Tiles.vol_union (h : Tiles K) (S : Finset α) :
    vol (unionOf K S) = ∑ i ∈ S, vol (K i) := by
  apply measureReal_biUnion_finset₀
  · exact fun _ _ _ _ hn => h.separate hn
  · exact fun i _ => (h.compact i).measurableSet.nullMeasurableSet
  · exact fun i _ => (h.compact i).measure_ne_top

lemma Tiles.sum_right (h : Tiles K) (ha : IsCompact A) (S : Finset α) (c : Space ι) (r : ℝ) :
    transfer A (unionOf K S) c r = ∑ i ∈ S, transfer A (K i) c r := by
  have he : pairs A (unionOf K S) c r = ⋃ i ∈ S, pairs A (K i) c r := by
    ext z
    constructor
    · rintro ⟨⟨hx,hy⟩,hp⟩
      obtain ⟨i,hi,hk⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨i,hi,⟨hx,hk⟩,hp⟩
    · intro hz
      obtain ⟨i,hi,⟨hx,hy⟩,hp⟩ := mem_iUnion₂.mp hz
      exact ⟨⟨hx,mem_iUnion₂.mpr ⟨i,hi,hy⟩⟩,hp⟩
  have hd {i j : α} (hn : i ≠ j) :
      AEDisjoint (productVolume ι) (pairs A (K i) c r) (pairs A (K j) c r) := by
    have hz : volume (K i ∩ K j) = 0 := h.separate hn
    have hu : productVolume ι (A ×ˢ (K i ∩ K j)) = 0 := by
      rw [productVolume,Measure.prod_prod,hz,mul_zero]
    apply measure_mono_null _ hu
    intro z hx
    exact ⟨hx.1.1.1,hx.1.1.2,hx.2.1.2⟩
  unfold transfer
  rw [he]
  exact measureReal_biUnion_finset₀ (fun _ _ _ _ hn => hd hn)
    (fun i _ => (pairs_compact ha (h.compact i) c r).measurableSet.nullMeasurableSet)
    (fun i _ => (pairs_compact ha (h.compact i) c r).measure_ne_top)

lemma Tiles.sum_left (h : Tiles K) (ha : IsCompact A) (S : Finset α) (c : Space ι) (r : ℝ) :
    transfer (unionOf K S) A c r = ∑ i ∈ S, transfer (K i) A c r := by
  rw [transfer_reverse (h.closed_union S) ha,h.sum_right ha]
  exact Finset.sum_congr rfl fun i _ => (transfer_reverse (h.compact i) ha c r).symm

def joint (K : α → Set (Space ι)) (c : Space ι) (r : ℝ) (i j : α) :=
  transfer (K i) (K j) c r + transfer (K j) (K i) c r

lemma joint_symm (K : α → Set (Space ι)) (c : Space ι) (r : ℝ) (i j : α) :
    joint K c r i j = joint K c r j i := add_comm _ _

theorem Tiles.cross (h : Tiles K) (S T : Finset α) (c : Space ι) (r : ℝ) :
    ∑ i ∈ S, ∑ j ∈ T, joint K c r i j =
      transfer (unionOf K S) (unionOf K T) c r + transfer (unionOf K T) (unionOf K S) c r := by
  rw [h.sum_left (h.closed_union T),h.sum_right (h.closed_union T),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.sum_right (h.compact i),h.sum_left (h.compact i),←Finset.sum_add_distrib]
  rfl

theorem Tiles.row_bound [Fintype α] (h : Tiles K) (c : Space ι) (hr : 0 ≤ r) (i : α) :
    ∑ j, joint K c r i j ≤ 2 * vol (K i) * cubeVol ι r := by
  unfold joint
  rw [Finset.sum_add_distrib,←h.sum_right (h.compact i),←h.sum_left (h.compact i),
    transfer_reverse (h.closed_union _) (h.compact i)]
  have he := add_le_add (transfer_upper (h.compact i) (h.closed_union Finset.univ) c hr)
    (transfer_upper (h.compact i) (h.closed_union Finset.univ) (-c) hr)
  exact he.trans_eq (by ring)

end
end BasisSampling.Geometry
