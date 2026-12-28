import WalkExecution

/-! The full ordinary branch. The input is the original rational
word followed by random bits. The machine returns either the masks
for the greedy pass or a request for another row of bits. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

namespace Ordinary
variable {k : ℕ}

theorem run (hk : Stream.Holds k) :
    ResultOrder (s:=fun i : Ordinary k => i.s) (fun i => i.s.oracle) size word
      (fun i => i.s.path hk (i.l+1) i.digits) := by
  let s := fun i : Ordinary k => i.s
  have hx := input_bound k
  have h := (read k).1
  have e := (resolution k).exponential hx
  have t := h.walkCount hx
  have u := h.walkUntil (s:=s) (c:=fun i => i.s.basisFrame) (D:=fun i => i.digits)
    hx (columns k) e (grid k) (fun _ => by positivity) t (fun i => i.s.slots hk)
  exact u.congr (fun i => i.s.walkPrefix_eq hk _ _)

theorem task (hk : Stream.Holds k) : Task hk :=
  (run hk).answerWord (input_bound k) ((read k).1.dim (input_bound k))
    (width k) (Computes.refl _ (input_bound k))

end Ordinary

theorem sufficient_repair (h : Repair.Task) : Atlas500.GroupC.TCS2861 :=
  sufficient (fun _ hk => Ordinary.task hk) h
end
end BasisSampling.Program.Tape
