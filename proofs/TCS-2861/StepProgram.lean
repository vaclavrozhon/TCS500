import SelectProgram

/-! A complete step of the lazy walk on a finite grid. Two leading
coordinates select whether to stay and which direction to try.
Each batch returns either a decision or a request for more digits. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma Computes.doubleDimension
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary (fun i => (s i).oracle) L x (fun i => 2 * (s i).dim) :=
  (Unary.constant _ hx 2).mul (h.dimensionOf hx) hx

lemma initialBatch (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (f : ι → ℕ) :
    Batch O L x (fun i => firstBatch (twin (f i))) := by
  intro κ p j w hw hi hc
  exact Form.project hw (fun i => twin (f (p i)) (.inl (j i))) hc

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hu : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (hb : Natural (fun i => (s i).oracle) L x b)
include h hx hv hu hb

lemma moveOrder {Y : ∀ i, Grid (2*(s i).dim) (b i)}
    (hd : Digits (fun i => (s i).oracle) L x Y) (side : Bool) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      moveAt (s i).hm (independence_ok (s i).I) (s i).base (σ i) (c i)
        (s i).layout side (Y i)) := by
  let a := fun i => firstBatch (twin (s i).dim)
  let t := fun i => batchRanks (a i) (Y i)
  have f : Batch (fun i => (s i).oracle) L x a := by
    intro κ p j w hw hi hc
    exact initialBatch (fun i => (s i).oracle) L x (fun i => (s i).dim) p j hw hi hc
  have n := h.doubleDimension hx
  have d := h.dimensionOf hx
  have g := f.ready (D:=Y) hx n d hb hd
  let V := fun i => propose (independence (s i).I) (s i).base (σ i) (c i)
      (s i).layout (twin (s i).dim) side (t i)
  have z : AxisForms (s:=s) (fun i => (s i).oracle) L x V := by
    intro κ p j w hw hi hc
    exact h.proposalForms (σ:=σ) hx hv hu t (f.ordering (D:=Y) n d hb hd) side p j hw hi hc
  have q := h.selectOrder (σ:=σ) (V:=V) (D:=Y) hx z hu n hb hd
  apply (ResultOrder.choose g hx q (ResultOrder.absent h hx)).congr
  intro i
  unfold Minimize.moveAt
  simp only [decide_eq_true_eq]
  erw [read_all (a i) (Y i)]
  by_cases r : allReady (a i) (Y i)
  · rw [if_pos r,if_pos r]; rfl
  · rw [if_neg r,if_neg r]; rfl

theorem stepOrder {Y : ∀ i, Grid (2*(s i).dim+1+1) (b i)}
    (hd : Digits (fun i => (s i).oracle) L x Y) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      stepAt (s i).hm (independence_ok (s i).I) (s i).base (c i)
        (s i).layout (σ i) (Y i)) := by
  have n := h.doubleDimension hx
  let Z := fun i => Y i ∘ Fin.succ
  let W := fun i => Z i ∘ Fin.succ
  have z : Digits (fun i => (s i).oracle) L x Z := by
    intro κ p j w hw hi hc
    exact hd p (fun i => (j i).succ) hw hi hc.succ
  have r : Digits (fun i => (s i).oracle) L x W := by
    intro κ p j w hw hi hc
    exact z p (fun i => (j i).succ) hw hi hc.succ
  have u := h.moveOrder (Y:=W) (σ:=σ) hx hv hu hb r
  have g := ResultOrder.proceed (z.half hx n hb) h hx (u true) (u false)
  have e := ResultOrder.present hx (h.dim hx) σ hu
  apply (ResultOrder.proceed (hd.half hx n.succ hb) h hx e g).congr
  intro i
  unfold stepAt
  congr 1
  funext stay
  cases stay with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,if_false]
    congr 1
    funext d
    cases d <;> rfl
end Computes
end
end BasisSampling.Program.Tape
