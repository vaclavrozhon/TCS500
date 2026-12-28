import Greedy

/-! Pair the upper endpoint of each increment with a lower endpoint.
Moving the last element to the first position is used only to complete
the bijection. Both endpoint coefficients vanish in that case. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}

def stepOrder (i : Fin n) (r : Order n) (σ : Order n) : Order n :=
  σ.trans (Equiv.swap (σ i) (r (σ i)))

lemma step_at (i : Fin n) (r σ : Order n) : stepOrder i r σ i = r (σ i) := by
  simp [stepOrder]

lemma undo (i : Fin n) (r σ : Order n) : stepOrder i r.symm (stepOrder i r σ) = σ := by
  ext j
  unfold stepOrder
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.symm_apply_apply]
  rw [Equiv.swap_comm (r (σ i))]
  simp

def move (i : Fin n) : Equiv.Perm (Order n) :=
  ⟨stepOrder i (finRotate n),stepOrder i (finRotate n).symm,undo i _,undo i (finRotate n).symm⟩

lemma rot_val (i : Fin n) : (finRotate n i).val = (i.val+1) % n := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma later (i : Fin n) (σ : Order n) (h : (σ i).val+1 < n) :
    (move i σ i).val = (σ i).val+1 := by
  change (stepOrder _ _ _ _).val = _
  rw [step_at, rot_val, Nat.mod_eq_of_lt h]

lemma wrap (i : Fin n) (σ : Order n) (h : (σ i).val+1 = n) :
    (move i σ i).val = 0 := by
  change (stepOrder _ _ _ _).val = _
  rw [step_at, rot_val, h, Nat.mod_self]

lemma same_pre (i : Fin n) (σ : Order n) (h : (σ i).val+1 < n)
    (k : ℕ) (hk : k ≠ (σ i).val+1) : pre σ k = pre (move i σ) k := by
  have hr : (finRotate n (σ i)).val = (σ i).val+1 := by rw [rot_val,Nat.mod_eq_of_lt h]
  ext j
  rw [mem_pre,mem_pre]
  change _ ↔ (Equiv.swap (σ i) (finRotate n (σ i)) (σ j)).val < k
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; omega
  · rw [h2]; omega
  · rfl

lemma exchange (hm : matroid I) (i : Fin n) (σ : Order n) (h : (σ i).val+1 < n) :
    (chosen I σ).erase i ⊆ (chosen I (move i σ)).erase i := by
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  refine mem_erase.mpr ⟨hne,?_⟩
  have hr : (finRotate n (σ i)).val = (σ i).val+1 := by rw [rot_val,Nat.mod_eq_of_lt h]
  have hpos : move i σ j =
      if σ j = finRotate n (σ i) then σ i else σ j := by
    change Equiv.swap (σ i) (finRotate n (σ i)) (σ j) = _
    rw [Equiv.swap_apply_def, if_neg (σ.injective.ne hne)]
  rw [mem_chosen, hpos]
  split_ifs with e
  · rw [← same_pre _ _ h _ (by omega : (σ i).val ≠ (σ i).val+1)]
    apply earlier hm σ j hj
    rw [e,hr]
    omega
  · have hk : (σ j).val ≠ (σ i).val+1 := by rw [← hr]; exact mt Fin.ext e
    rw [← same_pre _ _ h _ hk]
    exact (mem_chosen _ _ _).mp hj

end
end BasisSampling
