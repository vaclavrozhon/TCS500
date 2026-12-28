import BatchProgram
import OptionOrder

/-! The second batch orders the elements. A final scalar comparison
selects the destination or retains the current order. An unsettled
comparison in either part requests another row of random bits. -/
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

lemma Computes.tilePositions
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, Fin (s i).n → ℕ) (u : Comparable (fun i => (s i).oracle) L x a) :
    Positions (fun i => (s i).oracle) L x (fun i =>
      (orderedTile (s i).hm (independence_ok (s i).I) (s i).p (s i).order (a i)).val) := by
  apply h.byBlocks hx (fun i j => OrderDual.toDual (a i j))
  intro κ p j k w hw hi hj hk
  exact u p k j hw hi hk hj

lemma Computes.scoreBatch
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hv : AxisForms (fun i => (s i).oracle) L x V) :
    Batch (fun i => (s i).oracle) L x (fun i => scoreRow (s i).base (V i)) := by
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).scoreForm (V:=fun i => V (p i)) hw (hv.pull p hi) j hc

lemma select_formula (s : Instance) (i : s.Perm) {m b : ℕ} (v : s.AxisIndex → Row m)
    (x : Grid m b) :
    let a := scoreRow s.base v
    let j := orderedTile s.hm (independence_ok s.I) s.p s.order (batchRanks a x)
    selectAt s.hm (independence_ok s.I) s.base i v x =
      if allReady a x then
        (Binary.test (cap (independence s.I) s.base j v) x).bind
          (fun t => if t then some j else some i)
      else none := by
  dsimp only
  rw [selectAt,read_all]
  split
  · rw [Option.bind_some]
    dsimp only
    cases Binary.test _ _ with
    | none => rfl
    | some b => cases b <;> rfl
  · rfl

theorem Computes.selectOrder
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : AxisForms (fun i => (s i).oracle) L x V)
    (hs : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (hm : Unary (fun i => (s i).oracle) L x m)
    (hb : Natural (fun i => (s i).oracle) L x b)
    (hd : Digits (fun i => (s i).oracle) L x D) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      selectAt (s i).hm (independence_ok (s i).I) (s i).base (σ i) (V i) (D i)) := by
  let a := fun i => scoreRow (s i).base (V i)
  let t := fun i => batchRanks (a i) (D i)
  let j := fun i => orderedTile (s i).hm (independence_ok (s i).I) (s i).p (s i).order (t i)
  have f : Batch (fun i => (s i).oracle) L x a := by
    intro κ p k w hw hi hc
    exact h.scoreBatch (V:=V) hv p k hw hi hc
  have g := f.ready (D:=D) hx hm (h.dim hx) hb hd
  have hj : Positions (fun i => (s i).oracle) L x (fun i => (j i).val) := by
    intro κ p k w hw hi hc
    exact h.tilePositions hx t (f.ordering (D:=D) hm (h.dim hx) hb hd) p k hw hi hc
  have u := (h.capForm (V:=V) (σ:=j) hx hv hj).compare hx hm hb hd
  have r := ResultOrder.proceed u h hx (ResultOrder.present hx (h.dim hx) j hj)
    (ResultOrder.present hx (h.dim hx) σ hs)
  apply (ResultOrder.choose g hx r (ResultOrder.absent h hx)).congr
  intro i
  rw [select_formula (s i)]
  simp only [decide_eq_true_eq]
  rfl
end
end BasisSampling.Program.Tape
