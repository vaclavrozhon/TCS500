import TrialWord

/-! Connect the width computation and all trial outcomes, including
a retry, to the controller used by exact integer sampling. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Polar

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}
    {ν : Admissible I p r → ℝ} {a b k : ℕ}

theorem run_trial {T : Block 3 Q} {t : Table ν}
    (ht : OnTrial T t k) (hw : Scale ((encode p).length+2) 624 t.bits) :
    let x := encode p
    ∃ (s d : ℕ), Exec (beginRare T) (ask I) (buffer x false []) (state x false t.bits []) s ∧
      Decoder (tryRare T) (ask I) t x false d ∧
      Scale (x.length+2) (max k 630+2) s ∧ Scale (x.length+2) (max k 630+2) d := by
  intro x
  obtain ⟨⟨s,hs,hb⟩,ha⟩ := ht
  have hc := cost_rare x.length t.bits k hw
  refine ⟨1+s,_,(tag_exec _ _ false).then_do hs,?_,hc.weaken ?_,hc⟩
  · intro j hj
    let i : Fin (2^t.bits) := ⟨j,hj⟩
    obtain ⟨z,v,he,hr,hv⟩ := ha i
    have hu := join_exec (ask I) x (word t.bits i.val [])
    have hp : (word t.bits i.val []).length = t.bits := by rw [fresh_word,row_length]
    rw [hp] at hu
    rw [←fresh_word] at he
    have hg := hu.then_do ((tag_exec _ _ true).then_do he)
    refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left hv _) _,?_⟩
    change Returns x t.bits z (decode t j) at hr
    rw [decode] at hr
    split
    · rename_i h
      rw [if_pos h] at hr
      obtain ⟨w,rfl⟩ := hr
      exact ⟨w,hg⟩
    · rename_i h
      rw [if_neg h] at hr
      change z = _ at hr
      exact hr ▸ hg
  · exact (Nat.add_le_add_left hb _).trans (Nat.le_add_left _ _)
end Stream
end
end BasisSampling.Program
