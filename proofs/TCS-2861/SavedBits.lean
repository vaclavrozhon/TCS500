import FreshDigits

/-! The persistent word is the original self-delimiting input
followed by all completed rows of bits in chronological order.
Extending it only appends the newly generated row. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {m k : ℕ}

def history : (k : ℕ) → Prefix m k → Bits
  | 0,_ => []
  | k+1,x =>
    let z := (refineGrid m (2^k)).symm x
    history k z.1 ++ bitRow z.2

lemma history_next (x : Prefix m k) (v : Grid m 2) :
    history (k+1) (child x v) = history k x ++ bitRow v := by
  change history (k+1) (refineGrid m (2^k) (x,v)) = _
  let e := refineGrid m (2^k)
  change history k (e.symm (e (x,v))).1 ++ bitRow (e.symm (e (x,v))).2 = _
  rw [Equiv.symm_apply_apply]

lemma history_length (x : Prefix m k) : (history k x).length = k*m := by
  induction k with
  | zero => simp [history]
  | succ k ih =>
    rw [history,List.length_append,ih,row_length,Nat.succ_mul]

def saved (y : Bits) (x : Prefix m k) := y ++ history k x

def memory (y : Bits) (m : ℕ) : Layout m where
  digits := fresh m
  payload _ x := saved y x
  reply _ _ := false

lemma memory_start (y : Bits) (m : ℕ) :
    (memory y m).live (k:=0) (Plan.start m) = state y false m [] := by
  simp [Layout.live,memory,saved,history]

lemma memory_read (y : Bits) (x : Prefix m k) (i : Fin (2^m)) :
    (memory y m).read x i = state (saved y x) false 0 (bitRow (fresh m i)) := by
  simp only [Layout.read,memory,fresh_word]

lemma memory_next (y : Bits) (x : Prefix m k) (v : Grid m 2) :
    (memory y m).live (k:=k+1) (child x v) = state (saved y x ++ bitRow v) false m [] := by
  unfold Layout.live memory
  simp only [saved,List.append_assoc,history_next]
end Stream
end
end BasisSampling.Program
