import InputScan

/-! Splitting both requests into their input and randomness. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
set_option maxHeartbeats 850000
variable {s : ι → Instance}

lemma Computes.separate (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) :
    Computes O L x (fun i => (s i).input) ∧ Computes O L x z := by
  have ht := h.trailing hx
  refine ⟨?_,ht⟩
  have hl := (h.length hx).sub (ht.length hx) hx
  apply (h.takeBy hl hx).congr
  intro i
  simp only [List.length_append,Nat.add_sub_cancel]
  exact List.take_left

namespace Ordinary
lemma read (k : ℕ) :
    Computes (fun i : Ordinary k => i.s.oracle) size word (fun i => i.s.input) ∧
    Computes (fun i : Ordinary k => i.s.oracle) size word
      (fun i => Stream.history (i.l+1) i.digits) :=
  by
    have h : Computes (fun i : Ordinary k => i.s.oracle) size word
        (fun i => i.s.input ++ Stream.history (i.l+1) i.digits) := by
      apply (Computes.refl (fun i : Ordinary k => i.s.oracle) (input_bound k)).congr
      intro i; unfold word Stream.saved; rfl
    exact h.separate (input_bound k)
end Ordinary

namespace Repair

def randomness (u : Repair) : Bits :=
  match u.value with
  | none => []
  | some i => Stream.bitRow (Stream.fresh u.s.repairTable.bits i)

lemma tagged (u : Repair) : u.word = (u.value.isSome :: (u.s.input ++ u.randomness)) := by
  unfold word randomness
  cases u.value <;> simp

lemma read :
    Computes (fun i : Repair => i.s.oracle) size word (fun i => [i.value.isSome]) ∧
    Computes (fun i : Repair => i.s.oracle) size word (fun i => i.s.input) ∧
    Computes (fun i : Repair => i.s.oracle) size word randomness := by
  have hh := (Computes.refl (fun i : Repair => i.s.oracle) input_bound).congr tagged
  exact ⟨hh.head,hh.uncons.separate input_bound⟩

end Repair
end
end BasisSampling.Program.Tape
