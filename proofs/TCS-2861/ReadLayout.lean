import ReadDigits

/-! Recover the resolution, number of steps and random grid from
the saved word. The tape carries no separate precision field. -/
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

lemma Computes.capacity (h : Computes O L x y) (hx : Sized L x) (k : ℕ) :
    Unary O L x (fun i => Stream.capacity k (y i).length) :=
  (h.length hx).succ.succ.pow hx (2*k)

lemma Computes.precision (h : Computes O L x y) (hx : Sized L x) :
    Unary O L x (fun i => precise (y i)) :=
  (h.length hx).succ.succ.pow hx 3

lemma Computes.walkCount
    (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => stepsNeeded (s i).p (precise (s i).input)) := by
  have n := h.budgetN hx
  have d := (Unary.constant O hx 65536).mul (n.pow hx 3) hx
  have w := (Unary.constant O hx 4).mul (n.pow hx 2) hx
  have u := (Unary.constant O hx 2).mul (w.add (h.precision hx) hx).succ hx
  exact u.mul (d.pow hx 2) hx

namespace Ordinary
lemma width (k : ℕ) : Unary (fun i : Ordinary k => i.s.oracle) size word
    (fun i => Stream.capacity k i.s.input.length) :=
  (read k).1.capacity (input_bound k) k

lemma resolution (k : ℕ) :
    Unary (fun i : Ordinary k => i.s.oracle) size word (fun i => i.l+1) := by
  have w := input_bound k
  have t := ((read k).2.length w).binary w
  have v := t.div ((width k).binary w) w
  have a : Natural (fun i : Ordinary k => i.s.oracle) size word (fun i => i.l+1) := by
    apply v.congr
    intro i
    rw [Stream.history_length,Nat.mul_div_cancel]
    unfold Stream.capacity
    positivity
  apply Computes.smallNat a w
  exact (Short.arg size).below (fun i => by unfold size; omega)

lemma grid (k : ℕ) :
    Digits (fun i : Ordinary k => i.s.oracle) size word (fun i => i.digits) := by
  intro κ p j w hw hi hc
  exact (read k).2.digits (d:=fun i => i.digits) (width k) (resolution k) p j hw hi hc

end Ordinary
end
end BasisSampling.Program.Tape
