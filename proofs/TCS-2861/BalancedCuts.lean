import Slices

/-! A coordinate cut of one compact set can be matched by a cut of
the other set with exactly the same volume fraction. Endpoints and
cuts that discard a whole set are permitted. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]

variable {A B : Set (Space ι)}

lemma nonempty_of_positive (h : 0 < vol A) : A.Nonempty := by
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty.mp hn] at h
  simp [vol] at h

lemma slice_exists (ha : IsCompact A) (hn : A.Nonempty) (i : ι) {x : ℝ}
    (hx : 0 ≤ x) (hb : x ≤ vol A) : ∃ t, vol (lower A i t) = x := by
  obtain ⟨p,hp,hmin⟩ := ha.exists_isMinOn hn (continuous_apply i).continuousOn
  obtain ⟨q,hq,hmax⟩ := ha.exists_isMaxOn hn (continuous_apply i).continuousOn
  have he : lower A i (p i - 1) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have hu : z i ≤ p i - 1 := hz.2
    exact (hmin hz.1).not_gt (lt_of_le_of_lt hu (sub_lt_self _ one_pos))
  have hf : lower A i (q i) = A := inter_eq_left.mpr fun _ h => hmax h
  have hl : p i - 1 ≤ q i := (sub_le_self _ zero_le_one).trans (hmin hq)
  have hc := intermediate_value_Icc hl (continuous_slice ha i).continuousOn
  have h : x ∈ Icc (vol (lower A i (p i-1))) (vol (lower A i (q i))) := by
    rw [he,hf]
    exact ⟨by simpa [vol] using hx,hb⟩
  obtain ⟨t,_,ht⟩ := hc h
  exact ⟨t,ht⟩

theorem balanced (ha : IsCompact A) (hb : IsCompact B) (hA : 0 < vol A) (hB : 0 < vol B)
    (i : ι) (s : ℝ) :
    ∃ (t z : ℝ), 0 ≤ z ∧ z ≤ 1 ∧
      vol (lower A i s) = z * vol A ∧ vol (lower B i t) = z * vol B ∧
      vol (upper A i s) = (1-z) * vol A ∧ vol (upper B i t) = (1-z) * vol B := by
  let l := vol (lower A i s) / vol A
  have h₀ : 0 ≤ l := div_nonneg measureReal_nonneg hA.le
  have h₁ : l ≤ 1 := (div_le_one hA).mpr
    (measureReal_mono inter_subset_left ha.measure_ne_top)
  obtain ⟨t,ht⟩ := slice_exists hb (nonempty_of_positive hB) i
    (mul_nonneg h₀ hB.le) (mul_le_of_le_one_left hB.le h₁)
  have hl : vol (lower A i s) = l * vol A := (div_mul_cancel₀ _ hA.ne').symm
  exact ⟨t,l,h₀,h₁,hl,ht,by linarith [split_volume ha i s],by linarith [split_volume hb i t]⟩

end
end BasisSampling.Geometry
