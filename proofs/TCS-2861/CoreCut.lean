import Displacements

/-! Any cut of a star-shaped partition of a well-conditioned body.
The two sides need only be compact and closed under contraction.
Their volumes add because the cell overlaps are null. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

variable {d : ℝ} {H U V : Set (Space ι)}

theorem cut_estimate (h : Shape H) (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d)
    (hU : IsCompact U) (hV : IsCompact V)
    (hc : H = U ∪ V) (hs : vol H = vol U + vol V) (hm : vol U ≤ vol V)
    (hu : shrink (factor d) U ⊆ U) (hv : shrink (factor d) V ⊆ V) :
    4 * conduct d * vol U * (2*cubeVol ι (radius d)) ≤
      transfer U V (center ι d) (radius d) + transfer V U (center ι d) (radius d) := by
  obtain ⟨hl,hh⟩ := factor_bounds hd
  obtain ⟨hs₁,hs₂,hg,hg',hg'',_,_,hφ⟩ := constants hd hk
  have ha := shrink_mono (show U ⊆ H by rw [hc]; exact subset_union_left) (factor d)
  have hb := shrink_mono (show V ⊆ H by rw [hc]; exact subset_union_right) (factor d)
  have he := shrink_subset h.convex h.zero hl hh
  have hb' : (0:ℝ) < factor d ^ Fintype.card ι :=
    lt_of_lt_of_le (by norm_num) (core_fraction hd hk)
  have hp : 0 < vol (shrink (factor d) H) := by
    rw [shrink_vol hl]
    exact mul_pos hb' h.positive
  have hv' : vol (shrink (factor d) H) = vol (shrink (factor d) U) + vol (shrink (factor d) V) := by
    rw [shrink_vol hl,shrink_vol hl,shrink_vol hl,hs,mul_add]
  have hu' (x : Space ι) (hx : x ∈ shrink (factor d) U) :
      cube (center ι d) (radius d) x ⊆ U ∪ V := by
    rw [←hc]
    exact h.cube_in hd hk (ha hx)
  have ht := exit_volume hU hV (shrink_compact hU _) (shrink_compact hV _) hu hv
    (radius_pos hd) hs₁ hs₂ hu' (shrink_compact h.compact _) hp ha hb
    (shrink_convex h.convex _) (fun x hx y hy => h.diameter x (he hx) y (he hy))
    hv' hg hg' hg''
  rw [shrink_vol hl,shrink_vol hl,min_eq_left (mul_le_mul_of_nonneg_left hm hb'.le)] at ht
  rw [hφ]
  have hw := cube_pos ι (radius_pos hd)
  have hm' : 0 ≤ vol U := measureReal_nonneg
  have hf := core_fraction hd hk
  refine le_trans ?_ ht
  have e := mul_le_mul_of_nonneg_right hf (show 0 ≤ cubeVol ι (radius d)*gain d*vol U by positivity)
  linarith [show 0 ≤ cubeVol ι (radius d)*gain d*vol U by positivity]

end
end BasisSampling.Geometry
