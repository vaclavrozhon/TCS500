import ProductProgram

/-! Generating and comparing candidate column tables on the tapes.
Every candidate is selected by an actual minimum computation. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include v h hx

lemma product : Signed (fun i => (s i).oracle) L x
    (fun i => productZ (independence (s i).I) (c i)) := by
  let a := fun i j => factorAt (independence (s i).I) (c i) ((s i).layout.symm j)
  have f : Table (fun i => (s i).oracle) L x (fun i j => intWord (a i j)) := by
    apply Table.make hx (h.dimensionOf hx)
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    exact ((v.pull p hi).factor e hw _ (e.axisLength hw j hc)).word hw
  apply (f.prodInt hx (h.dimensionOf hx)).congr
  intro i
  exact Equiv.prod_comp (s i).layout.symm (factorAt (independence (s i).I) (c i))

lemma better (u : StoredColumns (fun i => (s i).oracle) L x d) :
    Gate (fun i => (s i).oracle) L x
      (fun i => wins (independence (s i).I) (s i).base (c i) (d i)) := by
  have a := (Signed.constant _ hx 2).mul ((v.determinant h hx).abs hx) hx
  have b := (u.determinant h hx).abs hx
  exact (a.mul (u.product h hx) hx).less (b.mul (v.product h hx) hx) hx

lemma update (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    {z : ∀ i, (s i).Perm × (s i).AxisIndex}
    (hz : Computes (fun i => (s i).oracle) L x (fun i => pairWord (s i) (z i))) :
    StoredColumns (fun i => (s i).oracle) L x (fun i => Function.update (c i) (a i) (z i)) := by
  apply StoredColumns.make h hx
  intro κ p j w hw hi hc
  have eq := hc.equal ((ha.reindex p).after hi) hw
  have e := hi.seq (h.reindex p)
  apply (Computes.choose eq hw (hi.seq (hz.reindex p)) ((v.pull p hi).lookup e hw j hc)).congr
  intro i
  by_cases he : j i = a (p i)
  · rw [if_pos (decide_eq_true (congrArg Subtype.val he)), he, Function.update_self]
  · rw [if_neg (fun ht => he (Subtype.ext (of_decide_eq_true ht))), Function.update_of_ne he]

theorem trial (a k : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val))
    (b : Bool) :
    StoredColumns (fun i => (s i).oracle) L x (fun i =>
      candidate (s i).hm (independence_ok (s i).I) (s i).base (c i) (a i,b,k i)) := by
  have hm := v.minimizingSet h hx a ha (Signed.constant _ hx (signOf b))
  let y := fun i => markOrder (s i).hm (independence_ok (s i).I) (s i).p (s i).order
    (witness (independence (s i).I) (s i).base (c i) (a i) (signOf b))
  have hs := Positions.word (σ:=fun i => (y i).val) (h.markedPositions hx hm) hx (h.dim hx)
  exact v.update h hx a ha (z:=fun i => (y i,k i)) (hs.pair hk hx)

end StoredColumns

lemma Computes.seedColumns
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    StoredColumns (fun i => (s i).oracle) L x (fun i => Polar.initial (s i).base) := by
  have e := Positions.word (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx)
  apply StoredColumns.make h hx
  intro κ p j w hw hi hc
  exact (hi.seq (e.reindex p)).pair hc hw
end
end BasisSampling.Program.Tape
