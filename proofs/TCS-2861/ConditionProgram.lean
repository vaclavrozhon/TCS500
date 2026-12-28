import PivotScan

/-! A polynomial-time machine for the full coordinate search.
Both the number of scans and the space occupied by their states
are bounded from the original input. No frame is given as advice. -/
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

lemma offer (a k : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val))
    (b : Bool) (u : StoredColumns (fun i => (s i).oracle) L x d) :
    StoredColumns (fun i => (s i).oracle) L x (fun i =>
      (s i).offer (c i) (a i,b,k i) (d i)) := by
  have t := v.trial h hx a k ha hk b
  apply (Computes.choose (v.better h hx t) hx t u).congr
  intro i
  simp only [Instance.offer,apply_ite (columnsWord (s i))]

lemma sweep (a : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
    (b : Bool) (u : StoredColumns (fun i => (s i).oracle) L x d) :
    StoredColumns (fun i => (s i).oracle) L x (fun i =>
      (s i).sweep (c i) (a i) b (d i)) := by
  apply u.scan h hx (fun i k t => (s i).offer (c i) (a i,b,k) t)
  intro κ p k r w hw hi hk hr
  exact (v.pull p hi).offer (hi.seq (h.reindex p)) hw _ k ((ha.reindex p).after hi) hk b hr

lemma advance :
    StoredColumns (fun i => (s i).oracle) L x (fun i => (s i).advance (c i)) := by
  simp only [Instance.advance_eq]
  apply v.scan h hx
  intro κ p j r w hw hi hj hr
  have e := hi.seq (h.reindex p)
  have f := v.pull p hi
  exact f.sweep e hw j hj true (f.sweep e hw j hj false hr)

end StoredColumns

theorem Computes.conditioning
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    StoredColumns (fun i => (s i).oracle) L x (fun i => (s i).basisFrame) := by
  let a := fun i j => search (s i).hm (independence_ok (s i).I) (s i).base j (Polar.initial (s i).base)
  apply (h.iterations hx).succ.forNat hx (fun i j => columnsWord (s i) (a i j))
  · exact h.seedColumns hx
  · intro κ p j _
    exact columns_size (c:=fun i => a (p i) (j i))
      ((h.dim hx).short.reindex p) ((h.dimensionOf hx).short.reindex p)
  · intro κ p j hj w hw hi hc hs
    have t : StoredColumns (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => a (p i) (j i)) := hs
    apply Computes.congr (t.advance (hi.seq (h.reindex p)) hw)
    intro i
    unfold a
    rw [Instance.forward]

theorem Ordinary.columns (k : ℕ) :
    StoredColumns (fun i : Ordinary k => i.s.oracle) size word (fun i => i.s.basisFrame) :=
  Computes.conditioning (s:=fun i : Ordinary k => i.s) (read k).1 (input_bound k)

theorem Repair.columns :
    StoredColumns (fun i : Repair => i.s.oracle) size word (fun i => i.s.basisFrame) :=
  Computes.conditioning (s:=fun i : Repair => i.s) read.2.1 input_bound
end
end BasisSampling.Program.Tape
