import GreedyPass

/-! Given any order as a sequence of singleton masks, the controller
outputs the exact greedy basis using the independence oracle. The
number of controller steps is uniform over all orders and all replies. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pass

variable {n : ℕ} {I : Subsets n → Prop}

@[simp] lemma size (S : Subsets n) : (setBits S).length = n := by simp [setBits]

lemma takeOr_insert (i : Fin n) (S : Subsets n) :
    takeOr (setBits {i}) (setBits S) = setBits (insert i S) := by
  apply List.ext_getElem
  · simp [takeOr]
  · intro j h h'
    simp [takeOr,setBits]

open scoped Classical in
lemma ask_set (I : Subsets n → Prop) (S : Subsets n) :
    ask I (setBits S) = decide (I S) := by
  simp [ask,inject_bits.eq_iff]

def masks (σ : Order n) (k : ℕ) : ℕ → Bits
  | 0 => []
  | l+1 => if h : k < n then
      setBits {σ.symm ⟨k,h⟩} ++ masks σ (k+1) l else []

lemma length_masks (σ : Order n) {k l : ℕ} (h : k+l ≤ n) :
    (masks σ k l).length = l*n := by
  induction l generalizing k with
  | zero => simp [masks]
  | succ l ih =>
    rw [masks,dif_pos (by omega),List.length_append,size,ih (by omega),Nat.succ_mul,add_comm]

def acc (I : Subsets n → Prop) (σ : Order n) (k : ℕ) := chosen I σ ∩ pre σ k

lemma accept (hm : matroid I) (σ : Order n) (i : Fin n) :
    let k := (σ i).val
    let B := acc I σ k
    (if ask I (setBits (insert i B)) then setBits (insert i B) else setBits B) =
      setBits (acc I σ (k+1)) := by
  classical
  dsimp only [acc]
  simp only [ask_set,decide_eq_true_eq,←greedy_test hm,pre_step]
  by_cases h : i ∈ chosen I σ
  · rw [if_pos h,inter_insert_of_mem h]
  · rw [if_neg h,inter_insert_of_notMem h]

lemma run_row (hm : matroid I) (σ : Order n) {k : ℕ} (hk : k < n) (tail : Bits) (b : Bool) :
    ∃ c, Exec round (ask I)
        (four (setBits {σ.symm ⟨k,hk⟩} ++ tail) (setBits (acc I σ k)) [] [] [] b)
        (four tail (setBits (acc I σ (k+1))) [] [] [] c) (4*n+3) := by
  let i := σ.symm ⟨k,hk⟩
  have h := process (ask I) (setBits {i}) (setBits (acc I σ k)) (by simp) tail b
  have e := accept hm σ i
  have hi : (σ i).val = k := by simp [i]
  dsimp only at h e
  rw [hi] at e
  rw [takeOr_insert,e,size] at h
  exact ⟨_,h⟩

lemma all_rows (hm : matroid I) (σ : Order n) {k l : ℕ} (h : k+l = n)
    (b : Bool) : ∃ c,
    Iter (nonempty 0) round (ask I)
      (four (masks σ k l) (setBits (acc I σ k)) [] [] [] b)
      (four [] (setBits (chosen I σ)) [] [] [] c) ((4*n+4)*l+1) := by
  induction l generalizing k b with
  | zero =>
    have : k = n := by omega
    subst k
    simp only [masks,acc,pre_all,inter_univ,mul_zero,zero_add]
    exact ⟨b,.stop (fun _ => rfl)⟩
  | succ l ih =>
    have hk : k < n := by omega
    have test : ∀ r, nonempty 0 (view (four (masks σ k (l+1)) (setBits (acc I σ k))
        [] [] [] b)) b r = true := by
      intro r
      change (masks σ k (l+1)).head?.isSome = true
      have hp : 0 < (masks σ k (l+1)).length := by
        rw [length_masks σ h.le]; exact Nat.mul_pos (by omega) (by omega)
      cases he : masks σ k (l+1) with
      | nil => rw [he] at hp; simp at hp
      | cons => rfl
    obtain ⟨w,step⟩ := run_row hm σ hk (masks σ (k+1) l) b
    obtain ⟨c,rest⟩ := ih (k:=k+1) (by omega) w
    have e : (4*n+4)*(l+1)+1 = (4*n+3) + ((4*n+4)*l+1) + 1 := by ring
    rw [e]
    refine ⟨c,.step (t:=4*n+3) test ?_ rest⟩
    rw [masks,dif_pos hk]
    exact step

def ready (σ : Order n) (b : Bool) : Store 3 :=
  four (masks σ 0 n) (setBits (∅ : Subsets n)) [] [] [] b

def steps (n : ℕ) := (4*n+4)*n+1 + (2*n+1)

theorem greedy_exec (hm : matroid I) (σ : Order n) (b : Bool) :
    ∃ c, Exec greedy (ask I) (ready σ b)
      (four [] [] [] [] [] c (setBits (chosen I σ)).reverse) (steps n) := by
  obtain ⟨c,h⟩ := all_rows hm σ (k:=0) (l:=n) (by simp) b
  have h' := (send_all (ask I) (setBits (chosen I σ)) [] c).exec
  rw [List.append_nil,size] at h'
  simp only [acc,pre_zero,inter_empty] at h
  exact ⟨c,h.exec.then_do h'⟩

end Pass
end
end BasisSampling.Program
