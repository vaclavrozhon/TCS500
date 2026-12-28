import TrialSelection
import TrialCode

/-! All parts of the correction from an exact entry algorithm.
The remaining input is a method for computing a single rational
transition probability within the larger budget. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Repair

abbrev source (i : Repair) := i.s

lemma allowance : Short size (fun i => i.s.allowance) := Short.arg size

variable (r : Rates source size word)
include r

theorem bits :
    Unary (fun i : Repair => i.s.oracle) size word (fun i => i.s.repairTable.bits) :=
  r.bits read.2.1 input_bound allowance

lemma valueProgram :
    Natural (fun i : Repair => i.s.oracle) size word trial :=
  read.2.2.trialNumber input_bound (bits r)

theorem task : Task := by
  have hx := input_bound
  have h := read.2.1
  have w := bits r
  have v := valueProgram r
  have d := r.size h hx allowance
  have g := Gate.two read.1 (v.less d hx) hx (· && ·)
  have a := ResultOrder.present hx (h.dim hx)
    (fun i => i.s.repairTable.select i.trial) (r.select h hx allowance v)
  have q := ResultOrder.choose g hx a (ResultOrder.absent h hx)
  have he : ResultOrder (s:=source) (fun i => i.s.oracle) size word
      (fun i => i.value.bind (fun j => Stream.decode i.s.repairTable j.val)) :=
    q.congr (fun i => i.trial_eq.symm)
  exact he.answerWord hx (h.dim hx) w h
end Repair

theorem sufficient_rates (r : Rates Repair.source Repair.size Repair.word) :
    Atlas500.GroupC.TCS2861 := sufficient_repair (Repair.task r)
end
end BasisSampling.Program.Tape
