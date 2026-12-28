import Rounding

/-! The oracle search below uses submodularity on the original
ground set. There are no assumptions on a separate rank oracle. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def Submodular (f : Subsets n → ℝ) :=
  ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

lemma extend (hm : matroid I) {S A : Subsets n} (ha : A ⊆ S) (hi : I A) :
    ∃ B, A ⊆ B ∧ Best I S B := by
  let L := S.powerset.filter (fun B => A ⊆ B ∧ I B)
  have hn : L.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ha,Subset.rfl,hi⟩⟩
  obtain ⟨B,hB,hmax⟩ := L.exists_max_image Finset.card hn
  obtain ⟨hs,hAB,hI⟩ := mem_filter.mp hB
  refine ⟨B,hAB,best_of_max hm (mem_powerset.mp hs) hI ?_⟩
  intro i hi hin h'
  have h : insert i B ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hs)),hAB.trans (subset_insert i _),h'⟩
  have hh := hmax _ h
  simp [card_insert_of_notMem hin] at hh

theorem rank_submodular (hm : matroid I) (S T : Subsets n) :
    rk I (S ∪ T) + rk I (S ∩ T) ≤ rk I S + rk I T := by
  obtain ⟨A,_,ha⟩ := extend hm (empty_subset (S ∩ T)) hm.1
  obtain ⟨B,hb,hB⟩ := extend hm (ha.1.trans
    (inter_subset_left.trans (subset_union_left (s₂:=T)))) ha.2.1
  have hs : (B ∩ S).card ≤ rk I S := rk_ge inter_subset_right
    (hm.2.1 _ _ inter_subset_left hB.2.1)
  have ht : (B ∩ T).card ≤ rk I T := rk_ge inter_subset_right
    (hm.2.1 _ _ inter_subset_left hB.2.1)
  have hu : B ⊆ (B ∩ S) ∪ (B ∩ T) := by
    intro x hx
    rcases mem_union.mp (hB.1 hx) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)
  have hi : A ⊆ (B ∩ S) ∩ (B ∩ T) := by
    intro x hx
    obtain ⟨hs',ht'⟩ := mem_inter.mp (ha.1 hx)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hb hx,hs'⟩,mem_inter.mpr ⟨hb hx,ht'⟩⟩
  rw [hB.eq,ha.eq]
  exact (Nat.add_le_add (card_le_card hu) (card_le_card hi)).trans
    ((card_union_add_card_inter _ _).le.trans (Nat.add_le_add hs ht))

theorem slack_submodular (hm : matroid I) (p : Fin n → ℚ) :
    Submodular (slack I p) := by
  intro S T
  have h : (rk I (S ∪ T):ℝ) + rk I (S ∩ T) ≤ rk I S + (rk I T:ℝ) := by
    exact_mod_cast rank_submodular hm S T
  unfold slack
  have e : (∑ i ∈ S ∪ T, (p i:ℝ)) + (∑ i ∈ S ∩ T, (p i:ℝ)) =
      (∑ i ∈ S, (p i:ℝ)) + ∑ i ∈ T, (p i:ℝ) := sum_union_inter
  linarith

end Polar
end
end BasisSampling.Program
