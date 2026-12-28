import Survey

/-! Recover the weak ordering of affine values from pairwise
comparisons. The rank counts strictly smaller entries. Equal values
give equal ranks, including ties on a shared face. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {n b : ℕ} {ι α : Type} [Fintype ι] [LinearOrder ι]

def pairs (ι : Type) [Fintype ι] [LinearOrder ι] : List (ι × ι) :=
  let l := (univ : Finset ι).sort (· ≤ ·)
  l.flatMap fun i => l.map fun j => (i,j)

lemma mem_pairs (a : ι × ι) : a ∈ pairs ι := by
  obtain ⟨i,j⟩ := a
  exact List.mem_flatMap.mpr ⟨i,(mem_sort _).mpr (mem_univ i),
    List.mem_map.mpr ⟨j,(mem_sort _).mpr (mem_univ j),rfl⟩⟩

lemma pairs_length (ι : Type) [Fintype ι] [LinearOrder ι] :
    (pairs ι).length = Fintype.card ι * Fintype.card ι := by
  simp [pairs,List.length_flatMap]

def difference (v : ι → Row n) (p : ι × ι) := (v p.2).minus (v p.1)

def ranks (a : ι × ι → Bool) (i : ι) := (univ.filter fun j => a (i,j) = false).card

noncomputable def orderedAt (v : ι → Row n) (x : Vec n) :=
  ranks (signs (difference v) x)

omit [LinearOrder ι] in
lemma strict_set (v : ι → Row n) (x : Vec n) (i : ι) :
    orderedAt v x i = (univ.filter fun j => (v j).val x < (v i).val x).card := by
  simp [orderedAt,ranks,signs,difference,sub_nonneg]

omit [LinearOrder ι] in
lemma ranks_le (v : ι → Row n) (x : Vec n) (i j : ι) :
    orderedAt v x i ≤ orderedAt v x j ↔ (v i).val x ≤ (v j).val x := by
  rw [strict_set,strict_set]
  constructor
  · intro h
    by_contra! hji
    have hh : (univ.filter fun a => (v a).val x < (v j).val x) ⊂
        (univ.filter fun a => (v a).val x < (v i).val x) := by
      constructor
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hji⟩
      · intro hs
        exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ j,hji⟩))).2
    exact h.not_gt (card_lt_card hh)
  · intro h
    exact card_le_card fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans_le h⟩

def compareRows (v : ι → Row n) (F : (ι → ℕ) → Plan n α) :=
  survey (difference v) (fun u => F (ranks u)) (pairs ι) (fun _ => false)

lemma compare_depth (v : ι → Row n) (F : (ι → ℕ) → Plan n α) {k : ℕ}
    (h : ∀ a, (F a).depth ≤ k) :
    (compareRows v F).depth ≤ k + Fintype.card ι * Fintype.card ι := by
  rw [←pairs_length]
  exact survey_depth _ _ (fun _ => h _) _ _

lemma compare_answer (v : ι → Row n) (F : (ι → ℕ) → Plan n α) (x : Vec n) :
    (compareRows v F).answer x = (F (orderedAt v x)).answer x :=
  survey_answer _ _ _ _ _ (fun _ hj => False.elim (hj (mem_pairs _)))

lemma compare_probe (v : ι → Row n) (F : (ι → ℕ) → Plan n α) (i : Grid n b) :
    (compareRows v F).probe i =
      (readTests (difference v) i (pairs ι) (fun _ => false)).bind
        fun u => (F (ranks u)).probe i := survey_probe _ _ _ _ _

end BasisSampling.Geometry.Exact.Binary.Plan
