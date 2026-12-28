import CompareRows

/-! From the ranks of the first batch of coordinates, form affine
rows for the successive spacings. The predecessor of the first
point is zero. Ties give zero gaps in any tie-breaking order. -/
namespace BasisSampling.Geometry.Exact.Spacings
open Compute Finset Binary.Plan
variable {d m : ℕ}

def projection (a : Fin d → Fin m) (i : Fin d) : Row m := Row.project (a i)

def interval (a : Fin d → Fin m) (t : Fin d → ℕ) (i : Fin d) :=
  let v := fun j => projection a (Tuple.sort t j)
  (v i).minus (if h : (Iio i).Nonempty then v ((Iio i).max' h) else Row.scalar 0)

lemma previous (y : Vec d) (i : Fin d) :
    (∑ j ∈ Iio i, gaps y j) =
      if h : (Iio i).Nonempty then y ((Iio i).max' h) else 0 := by
  split
  · rename_i h
    let j := (Iio i).max' h
    have hj : j < i := mem_Iio.mp (max'_mem _ _)
    have he : Iio i = Iic j := by
      ext k
      exact ⟨fun hk => mem_Iic.mpr (le_max' _ _ hk),
        fun hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hj)⟩
    change (∑ k ∈ Iio i, gaps y k) = y j
    rw [he,←initialSums_sum,recover]
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]

lemma interval_eq (a : Fin d → Fin m) (t : Fin d → ℕ) (x : Vec m) (i : Fin d) :
    (interval a t i).val x = gaps ((x ∘ a) ∘ Tuple.sort t) i := by
  let y := (x ∘ a) ∘ Tuple.sort t
  have hh : ∑ j ∈ Iic i, gaps y j = y i := by rw [←initialSums_sum,recover]
  rw [←sum_Iio_add_eq_sum_Iic,previous] at hh
  change _ = gaps y i
  rw [←sub_eq_iff_eq_add'.mpr hh.symm]
  unfold interval
  simp only [Row.val_minus]
  split <;> simp [y,projection]

lemma arranged (a : Fin d → Fin m) (x : Vec m) :
    arrange (x ∘ a) = (x ∘ a) ∘ Tuple.sort (orderedAt (projection a) x) := by
  apply (Tuple.comp_sort_eq_comp_iff_monotone.mpr _).symm
  intro i j hij
  have h := Tuple.monotone_sort (orderedAt (projection a) x) hij
  have hh := (ranks_le (projection a) x _ _).mp h
  simpa [projection] using hh

lemma spacing_row (a : Fin d → Fin m) (x : Vec m) (i : Fin d) :
    (interval a (orderedAt (projection a) x) i).val x = sample (x ∘ a) i := by
  rw [interval_eq,sample,arranged]

end BasisSampling.Geometry.Exact.Spacings
