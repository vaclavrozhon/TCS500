import OptionOrder

/-! Generating the singleton masks in order and writing the
tagged output expected by the greedy pass. -/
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

lemma masks_step {n : ℕ} (a : Order n) (j : ℕ) (hj : j < n) :
    masks a (n-(j+1)) (j+1) =
      setBits {a.symm ⟨n-(j+1),by omega⟩} ++ masks a (n-j) j := by
  rw [masks,dif_pos (show n-(j+1) < n by omega),show n-(j+1)+1 = n-j by omega]

lemma Positions.output {a : ∀ i, Order (f i)} (h : Positions O L x a)
    (hx : Sized L x) (hn : Unary O L x f) :
    Computes O L x (fun i => masks (a i) 0 (f i)) := by
  have e : Computes O L x (fun i => masks (a i) (f i-f i) (f i)) := by
    apply hn.forNat hx (fun i j => masks (a i) (f i-j) j)
    · exact Computes.constant O hx []
    · intro κ p j hj
      apply ((hn.short.mul hn.short).reindex p).below
      intro i
      rw [length_masks _ (by have := hj i; omega)]
      exact Nat.mul_le_mul_right _ (hj i)
    · intro κ p j hj w hw hi hc hs
      let k := fun i => (⟨f (p i)-(j i+1),by have := hj i; omega⟩ : Fin (f (p i)))
      have n := (hn.reindex p).after hi
      have hk := n.sub hc.succ hw
      have hu := Positions.inverse (σ:=fun i => a (p i)) (h.pull p hi) hw n k hk
      have z := (Mask.empty n hw).put hw (fun i => (a (p i)).symm (k i)) hu
      apply (Computes.append z hs hw).congr
      intro i; rw [masks_step _ _ (hj i)]; rfl
  exact e.congr (by intro i; rw [Nat.sub_self])

lemma Computes.reportWord (h : Computes O L x y) (k : Computes O L x z)
    (hx : Sized L x) (t : Bool) :
    Computes O L x (fun i => report t (y i) (z i)) :=
  ((h.reverse hx).pair k hx).cons t

lemma ResultOrder.answerWord {r : ∀ i, Option (s i).Perm} (h : ResultOrder O L x r)
    (hx : Sized L x) (hn : Unary O L x (fun i => (s i).n))
    (hm : Unary O L x m) (hp : Computes O L x y) :
    Computes O L x (fun i => (answer (y i) (m i) (r i)).bits) := by
  have t := Positions.output (a:=fun i => ((r i).getD (s i).base).val) h.contents hx hn
  have u := t.reportWord (Mask.empty hn hx) hx false
  have v := Computes.reportWord hm hp hx true
  apply (Computes.choose h.success hx u v).congr
  intro i
  cases r i <;> rfl
end
end BasisSampling.Program.Tape
