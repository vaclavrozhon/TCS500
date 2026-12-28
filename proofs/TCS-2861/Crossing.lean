import Proposal

/-! Any measurable set on which all sections have large volume
contributes a corresponding lower bound on the flow of pairs. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {r : ℝ} {c : Space ι} {U V D : Set (Space ι)}

lemma transfer_lower (hU : IsCompact U) (hV : IsCompact V)
    (hD : MeasurableSet D) (hs : D ⊆ U) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ D, w ≤ vol (cube c r x ∩ V)) :
    w * vol D ≤ transfer U V c r := by
  have he : ENNReal.ofReal w * volume D ≤ productVolume ι (pairs U V c r) := by
    rw [pair_integral hU hV,←setLIntegral_const,←lintegral_indicator hD]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (hs hx)]
      exact (ENNReal.ofReal_le_of_le_toReal (h x hx))
    · rw [indicator_of_notMem hx]
      exact bot_le
  have ht := ENNReal.toReal_mono (pairs_compact hU hV c r).measure_ne_top he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw] at ht
  exact ht

lemma quiet_sub (hA : IsCompact A) (V : Set (Space ι)) (c : Space ι) (r : ℝ) :
    closure (quiet A V c r) ⊆ A :=
  closure_minimal (fun _ hx => hx.1) hA.isClosed

lemma quiet_lower (hA : IsCompact A) (hU : IsCompact U) (hV : IsCompact V)
    (ha : A ⊆ U) (c : Space ι) (hr : 0 < r) :
    cubeVol ι r / 4 * (vol A - vol (closure (quiet A V c r))) ≤ transfer U V c r := by
  let L := closure (quiet A V c r)
  have he : vol (A \ L) = vol A - vol L :=
    measureReal_sdiff (quiet_sub hA V c r) isClosed_closure.measurableSet hA.measure_ne_top
  rw [←he]
  refine transfer_lower hU hV (hA.measurableSet.diff isClosed_closure.measurableSet)
    (fun _ hx => ha hx.1) (div_nonneg (cube_pos ι hr).le (by norm_num)) ?_
  intro x hx
  exact le_of_not_gt fun h => hx.2 (subset_closure ⟨hx.1,h.le⟩)

lemma exit_algebra {w X Y x y P Q : ℝ}
    (hw : 0 < w) (hb : 0 < b) (h₁ : b < 1)
    (hx : x ≤ X) (hy : y ≤ Y)
    (hl : w/4*(X-x) ≤ P) (hu : w/4*(Y-y) ≤ Q)
    (he : x+y+b/2*min x y ≤ X+Y) :
    w * b / 16 * min X Y ≤ P+Q := by
  have h : b/4 * min X Y ≤ X+Y-(x+y) := by
    have hm : min X Y ≤ min x y + (X+Y-(x+y)) := by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; linarith [min_le_left X Y]
      · rw [min_eq_right h]; linarith [min_le_right X Y]
    linarith [mul_le_mul_of_nonneg_left hm hb.le,
      mul_le_mul_of_nonneg_right h₁.le (by linarith : 0 ≤ X+Y-(x+y))]
  linarith [mul_le_mul_of_nonneg_left h hw.le]

theorem exit_volume (hU : IsCompact U) (hV : IsCompact V)
    (hA : IsCompact A) (hB : IsCompact B) (hAU : A ⊆ U) (hBV : B ⊆ V)
    (hr : 0 < r) (hs : δ ≤ 2*r) (h : (Fintype.card ι:ℝ) * δ ≤ r/2)
    (hc : ∀ x ∈ A, cube c r x ⊆ U ∪ V)
    (hC : IsCompact C) (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hv : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4) (hv' : vol C = vol A + vol B)
    (h₀ : 0 < b) (h₁ : b < 1) (ht : 4*b < δ) :
    cubeVol ι r * b / 16 * min (vol A) (vol B) ≤ transfer U V c r + transfer V U c r := by
  have he := quiet_volumes hU hV hr hs h hc hC hp ha hb hv hd h₀ h₁ ht
  rw [hv'] at he
  exact exit_algebra (cube_pos ι hr) h₀ h₁
    (measureReal_mono (quiet_sub hA V c r) hA.measure_ne_top)
    (measureReal_mono (quiet_sub hB U c r) hB.measure_ne_top)
    (quiet_lower hA hU hV hAU c hr) (quiet_lower hB hV hU hBV c hr) he

end
end BasisSampling.Geometry
