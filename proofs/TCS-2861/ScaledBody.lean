import NormalizeFlow

/-! Scale a body and any subcollection of its cells about the
origin. Every cell contains zero, so the scaled region is a subset
of its original region, even when their union is nonconvex. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def shrink (s : ℝ) (H : Set (Space ι)) := (fun x => s • x) '' H

omit [Fintype ι] in
lemma shrink_compact (ha : IsCompact A) (s : ℝ) : IsCompact (shrink s A) :=
  ha.image (by fun_prop)

omit [Fintype ι] in
lemma shrink_convex (ha : Convex ℝ A) (s : ℝ) : Convex ℝ (shrink s A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b h₁ h₂ he
  refine ⟨a • x + b • y,ha hx hy h₁ h₂ he,?_⟩
  dsimp
  rw [smul_add,smul_comm s a,smul_comm s b]

omit [Fintype ι] in
lemma shrink_mono (h : A ⊆ B) (s : ℝ) : shrink s A ⊆ shrink s B := image_mono h

omit [Fintype ι] in
lemma shrink_subset (ha : Convex ℝ A) (hz : 0 ∈ A) {s : ℝ} (hl : 0 ≤ s) (hu : s ≤ 1) :
    shrink s A ⊆ A := by
  rintro _ ⟨x,hx,rfl⟩
  simpa using ha hx hz hl (sub_nonneg.mpr hu) (add_sub_cancel _ _)

lemma shrink_vol {s : ℝ} (hs : 0 ≤ s) (A : Set (Space ι)) :
    vol (shrink s A) = s ^ Fintype.card ι * vol A := by
  have he := Measure.addHaar_smul_of_nonneg volume hs A
  change volume (shrink s A) = _ at he
  rw [vol,measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [Space,vol,measureReal_def]

structure Shape (H : Set (Space ι)) : Prop where
  compact : IsCompact H
  positive : 0 < vol H
  convex : Convex ℝ H
  bound : ∀ x ∈ H, ∀ i, |x i| ≤ 2
  inside : ∀ z : Space ι, (∀ i, 0 ≤ z i) → (∑ i, z i) ≤ 1 → z ∈ H

lemma Shape.zero (h : Shape A) : (0 : Space ι) ∈ A :=
  h.inside _ (by simp) (by simp)

lemma Shape.diameter (h : Shape A) (x : Space ι) (hx : x ∈ A)
    (y : Space ι) (hy : y ∈ A) (i : ι) : y i - x i ≤ 4 := by
  linarith [(abs_le.mp (h.bound x hx i)).1,(abs_le.mp (h.bound y hy i)).2]

variable {α : Type} {K : α → Set (Space ι)}

omit [Fintype ι] in
lemma shrink_region (ha : ∀ i, Convex ℝ (K i)) (hz : ∀ i, 0 ∈ K i)
    {s : ℝ} (hl : 0 ≤ s) (hu : s ≤ 1) (S : Finset α) :
    shrink s (unionOf K S) ⊆ unionOf K S := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,hi,shrink_subset (ha i) (hz i) hl hu ⟨x,he,rfl⟩⟩

end
end BasisSampling.Geometry
