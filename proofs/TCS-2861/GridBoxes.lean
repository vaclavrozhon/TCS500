import GridCount

/-! Half-open grid boxes partition the random cube exactly. Each
prefix vector has probability equal to its box volume. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}
noncomputable section

def unit (n : ℕ) := Set.univ.pi (fun _ : Fin n => Set.Ico (0:ℝ) 1)

lemma box_eq (hb : 0 < b) (i : Grid n b) :
    box i = Set.univ.pi (fun j => Set.Ico ((i j).val/(b:ℝ)) (((i j).val+1)/(b:ℝ))) := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  ext x
  simp only [box,Set.mem_ofPred_eq,Set.mem_univ_pi,Set.mem_Ico,div_le_iff₀' hh,lt_div_iff₀' hh]

lemma box_measurable (hb : 0 < b) (i : Grid n b) : MeasurableSet (box i) := by
  rw [box_eq hb]
  exact MeasurableSet.univ_pi (fun j => measurableSet_Ico)

lemma box_inside (hb : 0 < b) (i : Grid n b) : box i ⊆ unit n := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  intro x hx
  apply Set.mem_univ_pi.mpr
  intro j
  obtain ⟨hl,hu⟩ := hx j
  have he : ((i j).val:ℝ)+1 ≤ b := by exact_mod_cast (i j).isLt
  have hn : 0 ≤ (b:ℝ)*x j := (Nat.cast_nonneg _).trans hl
  exact ⟨nonneg_of_mul_nonneg_right hn hh,(mul_lt_mul_iff_right₀ hh).mp
    (by simpa using hu.trans_le he)⟩

lemma grid_partition (hb : 0 < b) : (⋃ i : Grid n b, box i) = unit n := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  apply Set.Subset.antisymm (Set.iUnion_subset (box_inside hb))
  intro x hx
  have ht := Set.mem_univ_pi.mp hx
  have hn (j) : 0 ≤ (b:ℝ)*x j := mul_nonneg hh.le (ht j).1
  have hl (j) : ⌊(b:ℝ)*x j⌋₊ < b :=
    (Nat.floor_lt (hn j)).mpr (by simpa using mul_lt_mul_of_pos_left (ht j).2 hh)
  let i : Grid n b := fun j => ⟨_,hl j⟩
  exact Set.mem_iUnion.mpr ⟨i,fun j => ⟨Nat.floor_le (hn j),Nat.lt_floor_add_one _⟩⟩

lemma box_disjoint {i j : Grid n b} (h : i ≠ j) : Disjoint (box i) (box j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply h
  funext k
  apply Fin.ext
  have h₁ : (i k).val < (j k).val+1 := by exact_mod_cast (hx k).1.trans_lt (hy k).2
  have h₂ : (j k).val < (i k).val+1 := by exact_mod_cast (hy k).1.trans_lt (hx k).2
  omega

lemma box_measure (hb : 0 < b) (i : Grid n b) :
    volume (box i) = ENNReal.ofReal ((b:ℝ)⁻¹)^n := by
  rw [box_eq hb,volume_pi_pi]
  have h (j : Fin n) : volume (Set.Ico ((i j).val/(b:ℝ)) (((i j).val+1)/(b:ℝ))) =
      ENNReal.ofReal ((b:ℝ)⁻¹) := by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [h]
  simp

lemma box_volume (hb : 0 < b) (i : Grid n b) :
    vol (box i) = 1/(b:ℝ)^n := by
  rw [vol,measureReal_def,box_measure hb,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
  simp [one_div]

lemma volume_union (hb : 0 < b) (s : Finset (Grid n b)) :
    vol (⋃ i ∈ s, box i) = (s.card:ℝ)/(b:ℝ)^n := by
  have hd : (s:Set (Grid n b)).PairwiseDisjoint box := fun _ _ _ _ h => box_disjoint h
  have hn (i : Grid n b) (_ : i ∈ s) : volume (box i) ≠ ⊤ := by rw [box_measure hb]; finiteness
  have hv := measureReal_biUnion_finset hd (fun i _ => box_measurable hb i) hn
  change vol (⋃ i ∈ s, box i) = ∑ i ∈ s, vol (box i) at hv
  rw [hv]
  simp [box_volume hb,div_eq_mul_inv]

end
end Binary
end BasisSampling.Geometry.Exact
