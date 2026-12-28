import FiniteCuts

/-! Match the cut fractions and add the two estimates. Repeating
this step first on the left input and then on the right reduces the
volume estimate to the case of two small sets. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

lemma scale_volume (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (t*u)^a * (t*v)^b = t * (u^a*v^b) := by
  rw [Real.mul_rpow ht hu,Real.mul_rpow ht hv,mul_mul_mul_comm,
    ←Real.rpow_add_of_nonneg ht ha hb,he,Real.rpow_one]

lemma combine_volume (ha : 0 < a) (hb : 0 < b) (he : a+b=1)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C) (i : ι) (s : ℝ)
    (hl : ∀ t, vol (lower A i s)^a * vol (lower B i t)^b ≤ vol (lower C i (a*s+b*t)))
    (hu : ∀ t, vol (upper A i s)^a * vol (upper B i t)^b ≤ vol (upper C i (a*s+b*t))) :
    vol A ^ a * vol B ^ b ≤ vol C := by
  rcases (measureReal_nonneg (μ:=volume) (s:=A)).eq_or_lt with hz|hn
  · rw [vol,←hz,Real.zero_rpow ha.ne',zero_mul]
    exact measureReal_nonneg
  rcases (measureReal_nonneg (μ:=volume) (s:=B)).eq_or_lt with hz|hm
  · change vol A ^ a * volume.real B ^ b ≤ vol C
    rw [←hz,Real.zero_rpow hb.ne',mul_zero]
    exact measureReal_nonneg
  obtain ⟨t,z,hz,hz',h₁,h₂,h₃,h₄⟩ := balanced hA hB hn hm i s
  have H := add_le_add (hl t) (hu t)
  rw [h₁,h₂,h₃,h₄,scale_volume ha.le hb.le he hz hn.le hm.le,
    scale_volume ha.le hb.le he (sub_nonneg.mpr hz') hn.le hm.le,
    ←add_mul,add_sub_cancel,one_mul,←split_volume hC] at H
  exact H

theorem first_small (ha : 0 < a) (hb : 0 < b) (he : a+b=1) (hd : 0 ≤ δ)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hs : spread A δ) {E : Finset (ι × ℝ)} (ht : Separates E B δ)
    (hr : Room a b δ A B C) : vol A ^ a * vol B ^ b ≤ vol C := by
  induction E using Finset.induction_on generalizing A B C with
  | empty =>
    rcases A.eq_empty_or_nonempty with h|hn
    · simp [h,vol,Real.zero_rpow ha.ne',measureReal_nonneg]
    rcases B.eq_empty_or_nonempty with h|hm
    · simp [h,vol,Real.zero_rpow hb.ne',measureReal_nonneg]
    exact small_sets ha.le hb.le he hd hA hB hC hn hm hs (done_spread ht) hr
  | @insert q E _ ih =>
    rw [mul_comm]
    apply combine_volume hb ha (by rw [add_comm,he]) hB hA hC q.1 q.2
    · intro t
      rw [mul_comm]
      exact ih (lower_compact hA _ _) (lower_compact hB _ _) (lower_compact hC _ _)
        (fun _ hx _ hy => hs _ hx.1 _ hy.1) (drop_left ht)
        (hr.swap.lower hb.le ha.le q.1 q.2 t).swap
    · intro t
      rw [mul_comm]
      exact ih (upper_compact hA _ _) (upper_compact hB _ _) (upper_compact hC _ _)
        (fun _ hx _ hy => hs _ hx.1 _ hy.1) (drop_right ht)
        (hr.swap.upper hb.le ha.le q.1 q.2 t).swap

theorem by_cuts (ha : 0 < a) (hb : 0 < b) (he : a+b=1) (hd : 0 ≤ δ)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    {D E : Finset (ι × ℝ)} (hs : Separates D A δ) (ht : Separates E B δ)
    (hr : Room a b δ A B C) : vol A ^ a * vol B ^ b ≤ vol C := by
  induction D using Finset.induction_on generalizing A B C with
  | empty => exact first_small ha hb he hd hA hB hC (done_spread hs) ht hr
  | @insert q D _ ih =>
    apply combine_volume ha hb he hA hB hC q.1 q.2
    · intro t
      exact ih (lower_compact hA _ _) (lower_compact hB _ _) (lower_compact hC _ _)
        (drop_left hs) (ht.mono inter_subset_left) (hr.lower ha.le hb.le _ _ t)
    · intro t
      exact ih (upper_compact hA _ _) (upper_compact hB _ _) (upper_compact hC _ _)
        (drop_right hs) (ht.mono inter_subset_left) (hr.upper ha.le hb.le _ _ t)

end
end BasisSampling.Geometry
