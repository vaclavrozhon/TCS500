import SearchCorrect

/-! Principal tight sets. The question whether i forces j can be
answered by a single submodular minimization, even for i = j. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def requiresSet (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) : Subsets n :=
  univ.filter (fun j => ∀ S, slack I p S = 0 → i ∈ S → j ∈ S)

lemma req_mem {i j : Fin n} :
    j ∈ requiresSet I p i ↔ ∀ S, slack I p S = 0 → i ∈ S → j ∈ S := by
  simp [requiresSet]

lemma req_self (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :
    i ∈ requiresSet I p i := req_mem.mpr fun _ _ h => h

lemma req_subset {i j : Fin n} (h : j ∈ requiresSet I p i) :
    requiresSet I p j ⊆ requiresSet I p i := by
  intro k hk
  exact req_mem.mpr fun S hz hi => req_mem.mp hk S hz (req_mem.mp h S hz hi)

def forceTest (I : Subsets n → Prop) (p : Fin n → ℚ) (i j : Fin n) (S : Subsets n) :=
  slack I p S + (1 - mark S i) + mark S j

theorem submodular_force (hm : matroid I) (p : Fin n → ℚ) (i j : Fin n) :
    Submodular (forceTest I p i j) := by
  intro S T
  have he (k : Fin n) := congrFun (mark_union S T) k
  simp only [Pi.add_apply] at he
  unfold forceTest
  linarith [slack_submodular hm p S T,he i,he j]

theorem force_oracle (hm : matroid I) (hp : Promised I p) (i j : Fin n) (M : Subsets n)
    (hM : ∀ S, forceTest I p i j M ≤ forceTest I p i j S) :
    j ∈ requiresSet I p i ↔ 0 < forceTest I p i j M := by
  rw [req_mem]
  constructor
  · intro h
    have hu := slack_nonneg hm hp M
    have himp := h M
    by_contra hn
    unfold forceTest mark at hn
    by_cases hi : i ∈ M <;> by_cases hj : j ∈ M <;> simp only [hi,hj,if_true,if_false] at hn <;>
      first | linarith | exact False.elim (hj (himp (by linarith) hi))
  · intro h S hz hi
    by_contra hj
    have hl := h.trans_le (hM S)
    simp [forceTest,mark,hz,hi,hj] at hl

lemma tight_closed (hm : matroid I) (hp : Promised I p) {S T : Subsets n}
    (hs : slack I p S = 0) (ht : slack I p T = 0) :
    slack I p (S ∪ T) = 0 ∧ slack I p (S ∩ T) = 0 := by
  have h := slack_submodular hm p S T
  have ha := slack_nonneg hm hp (S ∪ T)
  have hb := slack_nonneg hm hp (S ∩ T)
  constructor <;> linarith

lemma req_tight (hm : matroid I) (hp : Promised I p) (i : Fin n) :
    slack I p (requiresSet I p i) = 0 := by
  let L := univ.filter (fun S : Subsets n => slack I p S = 0 ∧ i ∈ S)
  have hn : L.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,slack_full hm hp,mem_univ _⟩⟩
  obtain ⟨A,hA,hmin⟩ := L.exists_min_image Finset.card hn
  obtain ⟨_,hz,hi⟩ := mem_filter.mp hA
  have eq : requiresSet I p i = A := by
    ext j
    rw [req_mem]
    refine ⟨fun h => h A hz hi,?_⟩
    intro hj S hs hs'
    have hm' : A ∩ S ∈ L := mem_filter.mpr
      ⟨mem_univ _,(tight_closed hm hp hz hs).2,mem_inter.mpr ⟨hi,hs'⟩⟩
    have he := eq_of_subset_of_card_le inter_subset_left (hmin _ hm')
    exact (mem_inter.mp (he.symm ▸ hj : j ∈ A ∩ S)).2
  rw [eq,hz]

lemma union_req (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    slack I p (S.biUnion (requiresSet I p)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert]
    exact (tight_closed hm hp (req_tight hm hp i) ih).1

theorem tight_iff (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    slack I p S = 0 ↔ ∀ i ∈ S, requiresSet I p i ⊆ S := by
  refine ⟨fun hz i hi _ hj => req_mem.mp hj S hz hi,fun h => ?_⟩
  have he : S.biUnion (requiresSet I p) = S := by
    ext j
    rw [mem_biUnion]
    exact ⟨fun ⟨i,hi,hj⟩ => h i hi hj,fun hj => ⟨j,hj,req_self I p j⟩⟩
  exact he ▸ union_req hm hp S

end Polar
end
end BasisSampling.Program
