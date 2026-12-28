import WalkPrefix
import OutputMasks

/-! Running all walk steps with a single bounded permutation as
state. Once a comparison fails, the tag continues to say that more
digits are needed. The payload is ignored in that case. -/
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

lemma ResultOrder.extend {r : ∀ i, Option (s i).Perm}
    (ht : ResultOrder (fun i => (s i).oracle) L x r)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hb : Natural (fun i => (s i).oracle) L x b)
    {Y : ∀ i, Grid (s i).block (b i)} (hd : Digits (fun i => (s i).oracle) L x Y) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun i =>
      (r i).bind (fun a => stepAt (s i).hm (independence_ok (s i).I) (s i).base
        (c i) (s i).layout a (Y i))) := by
  let a := fun i => (r i).getD (s i).base
  have t := h.stepOrder (Y:=Y) (σ:=a) hx hv ht.contents hb hd
  apply (ResultOrder.choose ht.success hx t (ResultOrder.absent h hx)).congr
  intro i
  unfold a
  cases r i <;> rfl

theorem Computes.walkUntil
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hb : Natural (fun i => (s i).oracle) L x b)
    (hd : Digits (fun i => (s i).oracle) L x D) (pos : ∀ i, 0 < b i)
    (ht : Unary (fun i => (s i).oracle) L x f) (room : ∀ i, (s i).block * f i ≤ m i) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x
      (fun i => (s i).walkPrefix (c i) (D i) (pos i) (f i)) := by
  let r := fun i j => (s i).walkPrefix (c i) (D i) (pos i) j
  apply ht.forNat hx (fun i j => optionWord (s i) (r i j))
  · exact ResultOrder.present hx (h.dim hx) (fun i => (s i).base) (h.orderPositions hx)
  · intro κ p j hj
    exact ResultOrder.bound ((h.dim hx).short.reindex p) (fun i => r (p i) (j i))
  · intro κ p j hj w hw hi hc hs
    have e := hi.seq (h.reindex p)
    have z := (e.doubleDimension hw).succ.succ.mul hc hw
    have hh (i : κ) : (s (p i)).block*j i + (s (p i)).block ≤ m (p i) := by
      rw [←Nat.mul_succ]
      exact (Nat.mul_le_mul_left _ (hj i)).trans (room _)
    have y : Digits (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => window (D (p i)) (pos (p i)) ((s (p i)).block * j i) (s (p i)).block) := by
      intro μ q a v hv hu ha
      exact Digits.windowOf (D:=fun i => D (p i)) (g:=fun i => (s (p i)).block)
        (hd.pull p hi) (fun i => pos (p i)) z hh q a hv hu ha
    have u : ResultOrder (s:=fun i => s (p i)) (fun i => (s (p i)).oracle)
        (fun i => L (p i)) w (fun i => r (p i) (j i)) := hs
    apply ResultOrder.congr (u.extend (Y:=fun i => window (D (p i)) (pos (p i))
      ((s (p i)).block * j i) (s (p i)).block) e hw (hv.pull p hi) ((hb.reindex p).after hi) y)
    intro i
    exact (Instance.walkPrefix_step _ _ _ _ _).symm
end
end BasisSampling.Program.Tape
