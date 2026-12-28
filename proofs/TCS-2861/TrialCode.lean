import TrialWeights

/-! The integer encoded by the trial bits. The Prove2Me program
uses the least significant bit first for this trial, in contrast
with the history of each individual grid coordinate. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

def trialValue (x : Bits) (n : ℕ) :=
  ∑ j : Fin n, (if x[j.val]?.getD false then 1 else 0) * 2^j.val

lemma trial_fresh {n : ℕ} (i : Fin (2^n)) :
    trialValue (Stream.bitRow (Stream.fresh n i)) n = i.val := by
  let a := finFunctionFinEquiv.symm i
  have he (j : Fin n) : (if Stream.unpackBit (a j) then 1 else 0) = (a j).val := by
    unfold Stream.unpackBit
    split <;> simp_all only [decide_eq_true_eq]
    omega
  calc
    _ = ∑ j : Fin n, (a j).val * 2^j.val := by
      apply sum_congr rfl
      intro j _
      change (if (Stream.bitRow a)[j.val]?.getD false then 1 else 0) * 2^j.val = _
      simp [Stream.bitRow,j.isLt,he]
    _ = _ := by rw [←finFunctionFinEquiv_apply]; simp [a]

lemma Computes.trialNumber (h : Computes O L x y) (hx : Sized L x) (hn : Unary O L x f) :
    Natural O L x (fun i => trialValue (y i) (f i)) := by
  refine (Natural.aggregate hx hn (fun i j =>
    (if (y i)[j.val]?.getD false then 1 else 0) * 2^j.val) ?_).1
  intro κ p j w hw hi hc
  have b := (hi.seq (h.reindex p)).bitAt hc hw
  have t := Gate.pickNat b hw (Natural.const _ hw 1) (Natural.const _ hw 0)
  exact t.times (hc.exponential hw) hw

namespace Repair
def trial (u : Repair) := trialValue u.randomness u.s.repairTable.bits
lemma trial_eq (u : Repair) :
    u.value.bind (fun i => Stream.decode u.s.repairTable i.val) =
      if u.value.isSome && decide (u.trial < u.s.repairTable.size) then
        some (u.s.repairTable.select u.trial)
      else none := by
  unfold trial randomness
  cases u.value with
  | none => rfl
  | some i => simp [trial_fresh,Stream.decode]
end Repair
end
end BasisSampling.Program.Tape
