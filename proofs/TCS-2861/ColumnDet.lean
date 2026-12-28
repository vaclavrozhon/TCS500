import ColumnStorage

/-! Indexed determinant evaluation and integer-scaled columns.
The reindexing used on the tapes is exactly the enumeration of the
free prefixes. It is also valid for an empty set of axes. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

lemma Computes.zdet
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (A : ∀ i, ZMat (s i).I (s i).p (s i).order)
    (read : ∀ {κ : Type} (p : κ → ι) (j k : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (k i).val) →
      Signed (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => A (p i) (j i) (k i))) :
    Signed (fun i => (s i).oracle) L x (fun i => detZ (A i)) := by
  let M := fun i => (A i).submatrix (s i).layout.symm (s i).layout.symm
  have hd := h.dimensionOf hx
  have H : Matrices (fun i => (s i).oracle) L x M := by
    apply Matrices.make hx hd
    intro κ p j k w hw hi hj hk
    have e := hi.seq (h.reindex p)
    exact read p _ _ hw hi (e.axisLength hw j hj) (e.axisLength hw k hk)
  apply (H.determinant hx hd).congr
  intro i
  rw [detZ_eq]
  exact Matrix.det_submatrix_equiv_self _ _

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include v h hx

lemma selectedPrefix (k : ∀ i, (s i).AxisIndex) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Mask (fun i => (s i).oracle) L x
      (fun i => pre (c i (k i)).1.val (c i (k i)).2.val) := by
  have hh := v.lookup h hx k hk
  exact Positions.prefixMask (σ:=fun i => (c i (k i)).1.val)
    hh.left.positions hx (h.dim hx) hh.right

lemma factor (k : ∀ i, (s i).AxisIndex) (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Signed (fun i => (s i).oracle) L x
      (fun i => factorAt (independence (s i).I) (c i) (k i)) :=
  h.slack hx (v.selectedPrefix h hx k hk)

lemma entry (j k : ∀ i, (s i).AxisIndex)
    (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Signed (fun i => (s i).oracle) L x
      (fun i => intFrame (s i).base (c i) (j i) (k i)) := by
  have a := Positions.rayValue (τ:=fun i => (s i).base) (h.orderPositions hx) hx
    (v.selectedPrefix h hx k hk) j hj
  apply (((h.common hx).cast hx).mul a hx).congr
  intro i
  rw [ray_entry (s i) (s i).base (c i (k i)).1 (j i) (c i (k i)).2]
  rfl

lemma determinant :
    Signed (fun i => (s i).oracle) L x (fun i => detZ (intFrame (s i).base (c i))) := by
  apply h.zdet hx
  intro κ p j k w hw hi hj hk
  exact (v.pull p hi).entry (hi.seq (h.reindex p)) hw j k hj hk

end StoredColumns
end
end BasisSampling.Program.Tape
