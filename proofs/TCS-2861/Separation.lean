import BrunnMinkowski

/-! Expanding a compact subset of at most half the volume of a
convex core. It suffices to gain a fraction b/2. Applying the
arithmetic-geometric mean inequality to the complementary powers
avoids logarithmic estimates. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

lemma geometric_growth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hs : 2*x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    x + b/2*x ≤ x^a * y^b := by
  let z := x^a * y^b
  have hz : 0 ≤ z := mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy.le _)
  have heq : z * (x^b*y^a) = x*y := by
    unfold z
    rw [mul_mul_mul_comm,←Real.rpow_add_of_nonneg hx ha hb,
      ←Real.rpow_add_of_nonneg hy.le hb ha,add_comm b a,he,Real.rpow_one,Real.rpow_one]
  have h : x^b*y^a ≤ (1-b/2)*y := by
    refine (Real.geom_mean_le_arith_mean2_weighted hb ha hx hy.le (by rw [add_comm,he])).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs hb,congrArg (fun t => t*y) he]
  have h' : x ≤ z*(1-b/2) := by
    apply le_of_mul_le_mul_right _ hy
    rw [←heq,mul_assoc z (1-b/2) y]
    exact mul_le_mul_of_nonneg_left h hz
  have hxz : x ≤ z := h'.trans (mul_le_of_le_one_right hz (by linarith))
  change x + b/2*x ≤ z
  nlinarith [mul_le_mul_of_nonneg_left hxz hb]

lemma separate_growth (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∃ i, 4*b < |y i - x i|)
    (h₀ : 0 < b) (h₁ : b < 1) (hm : vol A ≤ vol B) :
    vol A + vol B + b/2*vol A ≤ vol C := by
  have hsep : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := hs x hx x hy
    rw [sub_self,abs_zero] at hi
    linarith
  have bound {D : Set (Space ι)} (hD : IsCompact D) (hsub : D ⊆ C) (hne : Disjoint D B) :
      vol D + vol B ≤ vol C := by
    have hu := measureReal_mono (μ:=volume) (union_subset hsub hb) hC.measure_ne_top
    rwa [measureReal_union hne hB.measurableSet hD.measure_ne_top hB.measure_ne_top] at hu
  have hh : 2*vol A ≤ vol C := by linarith [bound hA ha hsep]
  have hg := geometric_growth measureReal_nonneg hp hh (sub_nonneg.mpr h₁.le)
    h₀.le (sub_add_cancel 1 b)
  have he := brunn_minkowski (sub_pos.mpr h₁) h₀ (sub_add_cancel 1 b) hA hC
  have hin : combination (1-b) b A C ⊆ C := by
    rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact hc (ha hx) hy (sub_nonneg.mpr h₁.le) h₀.le (sub_add_cancel 1 b)
  have hout : Disjoint (combination (1-b) b A C) B := by
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ hz
    obtain ⟨i,hi⟩ := hs x hx _ hz
    dsimp [blend] at hi
    apply hi.not_ge
    have hu := mul_le_mul_of_nonneg_left (hd x (ha hx) y hy i) h₀.le
    have hl := mul_le_mul_of_nonneg_left (hd y hy x (ha hx) i) h₀.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [bound (combination_compact hA hC _ _) hin hout]

theorem separated_sets (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∃ i, 4*b < |y i - x i|)
    (h₀ : 0 < b) (h₁ : b < 1) :
    vol A + vol B + b/2 * min (vol A) (vol B) ≤ vol C := by
  rcases le_total (vol A) (vol B) with he|he
  · rw [min_eq_left he]
    exact separate_growth hA hB hC hp ha hb hc hd hs h₀ h₁ he
  · rw [min_eq_right he,add_comm (vol A)]
    refine separate_growth hB hA hC hp hb ha hc hd ?_ h₀ h₁ he
    intro y hy x hx
    obtain ⟨i,hi⟩ := hs x hx y hy
    exact ⟨i,by rw [abs_sub_comm]; exact hi⟩

end
end BasisSampling.Geometry
