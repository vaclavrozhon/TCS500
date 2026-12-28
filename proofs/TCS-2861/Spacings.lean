import TreeSample

/-! Drawing a point of the standard simplex by taking successive
spacings. Partial sums send the simplex bijectively to the ordered
part of the cube. The triangular matrix has determinant one. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

def standard (n : ℕ) : Set (Vec n) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
def closed (n : ℕ) : Set (Vec n) := Set.Icc 0 1
def ordered (n : ℕ) : Set (Vec n) := {x | x ∈ closed n ∧ Monotone x}
def initialSums (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

lemma det_initialSums (n : ℕ) : (initialSums n).det = 1 := by
  apply Eq.trans (Matrix.det_of_isLowerTriangular _ ?_)
  · simp [initialSums]
  · intro i j h
    exact if_neg (not_le_of_gt h)

lemma initialSums_sum (x : Vec n) (i : Fin n) :
    (initialSums n).mulVec x i = ∑ j ∈ Finset.Iic i, x j := by
  have he : Finset.Iic i = Finset.univ.filter (fun j => j ≤ i) := by ext; simp
  rw [he,Finset.sum_filter]
  simp [initialSums,Matrix.mulVec,dotProduct,ite_mul]

lemma initialSums_map (x : Vec n) (h : x ∈ standard n) :
    (initialSums n).mulVec x ∈ ordered n := by
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun i j hij => ?_⟩
  · rw [initialSums_sum]
    exact Finset.sum_nonneg fun j _ => h.1 j
  · rw [initialSums_sum]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => h.1 j)) h.2
  · rw [initialSums_sum,initialSums_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij) (fun j _ _ => h.1 j)

lemma previous_le (x : Vec n) (h : (initialSums n).mulVec x ∈ ordered n) (i : Fin n) :
    ∑ j ∈ Finset.Iio i, x j ≤ (initialSums n).mulVec x i := by
  rcases (Finset.Iio i).eq_empty_or_nonempty with he|hn
  · rw [he,Finset.sum_empty]
    exact h.1.1 i
  · let a := (Finset.Iio i).max' hn
    have ha : a < i := Finset.mem_Iio.mp (Finset.max'_mem _ _)
    have he : Finset.Iio i = Finset.Iic a := by
      ext j
      exact ⟨fun hj => Finset.mem_Iic.mpr (Finset.le_max' _ _ hj),
        fun hj => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hj).trans_lt ha)⟩
    rw [he,←initialSums_sum]
    exact h.2 ha.le

lemma initialSums_iff (x : Vec n) : (initialSums n).mulVec x ∈ ordered n ↔ x ∈ standard n := by
  refine ⟨fun h => ⟨?_,?_⟩,initialSums_map x⟩
  · intro i
    have hh := previous_le x h i
    rw [initialSums_sum,←Finset.sum_Iio_add_eq_sum_Iic] at hh
    exact (le_add_iff_nonneg_right _).mp hh
  · rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he|hn
    · simp [he]
    · let j := Finset.univ.max' hn
      have hh := h.1.2 j
      have hu : Finset.Iic j = Finset.univ := Finset.eq_univ_of_forall (fun i =>
        Finset.mem_Iic.mpr (Finset.le_max' _ _ (Finset.mem_univ _)))
      rw [initialSums_sum,hu] at hh
      exact hh

def gaps (y : Vec n) := (initialSums n)⁻¹.mulVec y

lemma recover (y : Vec n) : (initialSums n).mulVec (gaps y) = y := by
  rw [gaps,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
    (by rw [det_initialSums]; exact isUnit_one),Matrix.one_mulVec]

lemma recover' (x : Vec n) : gaps ((initialSums n).mulVec x) = x := by
  rw [gaps,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (by rw [det_initialSums]; exact isUnit_one),Matrix.one_mulVec]

end
end Spacings
end BasisSampling.Geometry.Exact
