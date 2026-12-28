import TrialWeights

/-! A left-to-right scan of the list used by the decoder. Extending
a prefix changes the answer precisely on the new half-open interval,
which is empty for a zero-weight or unused address. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma pick_append {α : Type} (a : α) (w : α → ℕ) (l : List α) (x : α) (i : ℕ) :
    pick a w (l++[x]) i =
      if (l.map w).sum ≤ i ∧ i < (l.map w).sum + w x then x else pick a w l i := by
  induction l generalizing i with
  | nil => simp [pick]
  | cons y l ih =>
    simp only [List.cons_append,pick]
    simp only [List.map_cons,List.sum_cons]
    by_cases h : i < w y
    · simp [h,show ¬w y + (l.map w).sum ≤ i by omega]
    · rw [if_neg h,if_neg h,ih]
      congr 1
      exact propext (by omega)

lemma increment_sum {α : Type} (a : α) (w : α → ℕ) (u : Option α) :
    (u.toList.map w).sum = if u.isSome then w (u.getD a) else 0 := by
  cases u <;> simp

lemma increment_pick {α : Type} (a : α) (w : α → ℕ) (l : List α) (u : Option α) (i : ℕ) :
    pick a w (l++u.toList) i =
      if (l.map w).sum ≤ i ∧ i < (l.map w).sum + (if u.isSome then w (u.getD a) else 0)
      then u.getD a else pick a w l i := by
  cases u with
  | none => simp [show ¬((l.map w).sum ≤ i ∧ i < (l.map w).sum) by omega]
  | some b => simpa using pick_append a w l b i

namespace Instance
variable (s : Instance)

def segment (k : ℕ) := ((List.finRange s.slotsCount).take k).filterMap s.decoded
def total (k : ℕ) := ((s.segment k).map s.repairTable.w).sum
def chosenAt (i k : ℕ) := pick s.base s.repairTable.w (s.segment k) i
def increment (j : s.Index) :=
  if (s.decoded j).isSome then s.repairTable.w (s.atIndex j) else 0
def scanWord (i k : ℕ) :=
  frame (bin (s.total k)) (permutationWord (s.chosenAt i k).val)

lemma segment_done : s.segment s.slotsCount = s.listing := by
  rw [segment,List.take_of_length_le (List.length_finRange.le)]
  rfl

lemma sumBound (k : ℕ) : s.total k ≤ s.repairTable.size := by
  have he : s.segment k ++ ((List.finRange s.slotsCount).drop k).filterMap s.decoded =
      s.repairTable.xs := by
    rw [segment,←List.filterMap_append,List.take_append_drop]
    rfl
  rw [total,BitsDraw.Table.size,←he,List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

lemma segment_succ (j : s.Index) :
    s.segment (j.val+1) = s.segment j.val ++ (s.decoded j).toList := by
  rw [segment,segment,List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact j.isLt),
    List.filterMap_append,List.getElem_finRange]
  have e : (Fin.cast List.length_finRange
    (⟨j.val,show j.val < (List.finRange s.slotsCount).length by simp⟩ :
      Fin (List.finRange s.slotsCount).length)) = j := Fin.ext rfl
  rw [e]
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases s.decoded j <;> rfl

lemma total_succ (j : s.Index) : s.total (j.val+1) = s.total j.val + s.increment j := by
  rw [total,total,segment_succ,List.map_append,List.sum_append,increment,atIndex]
  exact congrArg _ (increment_sum s.base s.repairTable.w (s.decoded j))

lemma chosen_succ (i : ℕ) (j : s.Index) :
    s.chosenAt i (j.val+1) =
      if s.total j.val ≤ i ∧ i < s.total j.val + s.increment j
      then s.atIndex j else s.chosenAt i j.val := by
  rw [chosenAt,chosenAt,segment_succ,increment,atIndex]
  exact increment_pick s.base s.repairTable.w (s.segment j.val) (s.decoded j) i

lemma chosen_final (i : ℕ) : s.chosenAt i s.slotsCount = s.repairTable.select i := by
  rw [chosenAt,segment_done]; rfl

end Instance
end
end BasisSampling.Program.Tape
