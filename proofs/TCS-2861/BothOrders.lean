import InputChain

/-! Initial order for the two actual word formats. Neither branch
receives a chain, an independence table or a minimizer as advice. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Ordinary.positions (k : ℕ) :
    Positions (fun i : Ordinary k => i.s.oracle) size word (fun i => i.s.order) := by
  intro κ p j w hw hi hj
  exact Computes.orderPositions (s:=fun i : Ordinary k => i.s) (read k).1
    (input_bound k) p j hw hi hj

lemma Repair.positions :
    Positions (fun i : Repair => i.s.oracle) size word (fun i => i.s.order) := by
  intro κ p j w hw hi hj
  exact Computes.orderPositions (s:=fun i : Repair => i.s) read.2.1
    input_bound p j hw hi hj
end
end BasisSampling.Program.Tape
