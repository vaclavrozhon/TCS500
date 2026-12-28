import BlockSorting

/-! Obtain an admissible order with the required gap inequalities
by one sort. The comparison proof allows integer keys even when
the values for which we want the inequalities are real. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

variable {α : Type} [LinearOrder α]

def sortKey (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n)
    (x : Fin n → α) : Admissible I p r :=
  ⟨byBlock (cutsZ O p r) r x,sorted_compatible _ (cuts_eq hm ho p r) _⟩

lemma sorted_gaps (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (r : Order n) (x : Fin n → α) (y : Score n) (hx : ∀ i j, x i ≤ x j → y j ≤ y i)
    (k : Axis I p r) : 0 ≤ gaps (sortKey hm ho p r x) y k := by
  let σ := sortKey hm ho p r x
  obtain ⟨hl,hu⟩ := bounds hm hp k
  let a : Fin n := ⟨k.val-1,by omega⟩
  let b : Fin n := ⟨k.val,hu⟩
  let i := σ.val.symm a
  let j := σ.val.symm b
  have hi : σ.val i = a := σ.val.apply_symm_apply a
  have hj : σ.val j = b := σ.val.apply_symm_apply b
  have hb : byBlock (cutsZ O p r) r x i ≤ byBlock (cutsZ O p r) r x j := by
    change σ.val i ≤ σ.val j
    rw [hi,hj]
    exact Fin.le_def.mpr (Nat.sub_le _ _)
  have he : sectionOf (cutsZ O p r) (r i).val = sectionOf (cutsZ O p r) (r j).val := by
    rw [cuts_eq hm ho,section_preserved σ,section_preserved σ,hi,hj]
    exact adjacent_eq (mem_sdiff.mp k.property).2
  have hxy := hx i j ((ordered hb).resolve_left (not_lt.mpr he.ge)).2
  rw [gaps,diff,sub_nonneg,Polar.pos,dif_pos hu,Polar.pos,dif_pos (show k.val-1<n by omega)]
  exact hxy

def markOrder (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n)
    (S : Subsets n) : Admissible I p r :=
  sortKey hm ho p r (fun i => if i ∈ S then (0:ℕ) else 1)

lemma markOrder_nonneg (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (r : Order n) (S : Subsets n) (j : Axis I p r) :
    0 ≤ ray (markOrder hm ho p r S) S j := by
  unfold ray markOrder
  apply sorted_gaps hm ho hp
  intro i k
  unfold Polar.mark
  split_ifs <;> norm_num

end
end BasisSampling.Program.Minimize
