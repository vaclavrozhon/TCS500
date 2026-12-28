import OrdinaryInput

/-! The two possible requests in the correction branch have
different tags. In this branch polynomial cost in the budget
2^((L+2)^2) suffices for the required exponential estimate. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

structure Repair where
  s : Instance
  value : Option (Fin (2^s.repairTable.bits))

namespace Repair

variable (u : Repair)

def size := 2^((u.s.input.length+2)^2)
def word : Bits :=
  match u.value with
  | none => false :: u.s.input
  | some i => true :: (u.s.input ++ Stream.bitRow (Stream.fresh u.s.repairTable.bits i))

def reply : Answer :=
  answer u.s.input u.s.repairTable.bits
    (u.value.bind fun i => Stream.decode u.s.repairTable i.val)

def Task := Computes (fun i : Repair => i.s.oracle) size word (fun i => i.reply.bits)

set_option exponentiation.threshold 1024 in
lemma input_bound : Sized size word := by
  have hw : Short size (fun i => i.s.repairTable.bits) := by
    refine ⟨1,624,fun i => ?_⟩
    rw [one_mul]
    apply i.s.repair_width.trans
    unfold size
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  have hx : Short size (fun i => i.s.input.length) := by
    refine (Short.arg size).below (fun i => ?_)
    have hc := Scale.self (show 1 ≤ i.s.input.length+2 by omega)
    unfold Scale at hc
    rw [one_mul] at hc
    exact (Nat.le_add_right _ 2).trans hc
  apply ((hx.add hw).add (.const _ 1)).below
  intro i
  cases h : i.value <;> simp [word,h,Stream.row_length]

theorem implement (ht : Task) :
    ∃ (Q : Type) (_ : Fintype Q) (T : Block 3 Q) (K : ℕ),
      ∀ s : Instance, Stream.OnTrial T s.repairTable K := by
  obtain ⟨Q,hQ,T,f,hf,hT⟩ := extract
    (n:=fun i : Repair => i.s.n) (I:=fun i => i.s.I) (A:=reply)
    (fun i => i.s.hn) ht
  obtain ⟨K,h⟩ := Short.rare (L:=fun i : Repair => i.s.input.length) hf
  refine ⟨Q,hQ,T,K,fun s => ⟨?_,?_⟩⟩
  · obtain ⟨v,hv,he⟩ := hT ⟨s,none⟩
    exact ⟨v,he,(h ⟨s,none⟩).weaken hv⟩
  · intro j
    let i : Repair := ⟨s,some j⟩
    obtain ⟨v,hv,he⟩ := hT i
    exact ⟨i.reply.store,v,he,answer_ok _ _ _,(h i).weaken hv⟩

end Repair
end
end BasisSampling.Program.Tape
