import TightSets
import Mathlib.Data.Fin.Tuple.Sort

/-! Sort by the number of forced elements. Ties are broken by the
smallest element with that same set of requirements. This keeps every
equivalence class contiguous without examining all tight sets. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def sameSet (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :=
  univ.filter (fun j => requiresSet I p j = requiresSet I p i)

lemma same_nonempty (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :
    (sameSet I p i).Nonempty := ⟨i,by simp [sameSet]⟩

def rep (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) : Fin n :=
  (sameSet I p i).min' (same_nonempty I p i)

def key (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :=
  (requiresSet I p i).card * n + (rep I p i).val

lemma rep_set (I : Subsets n → Prop) (p : Fin n → ℚ) (i : Fin n) :
    requiresSet I p (rep I p i) = requiresSet I p i :=
  (mem_filter.mp (min'_mem _ (same_nonempty I p i))).2

lemma key_lt {i j : Fin n} (h : (requiresSet I p i).card < (requiresSet I p j).card) :
    key I p i < key I p j := by
  have he := Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr h)
  rw [Nat.succ_mul] at he
  unfold key
  have := (rep I p i).isLt
  omega

lemma eq_key {i j : Fin n} :
    key I p i = key I p j ↔ requiresSet I p i = requiresSet I p j := by
  constructor
  · intro h
    have hc : (requiresSet I p i).card = (requiresSet I p j).card := by
      exact le_antisymm (le_of_not_gt fun hl => (key_lt hl).ne h.symm)
        (le_of_not_gt fun hl => (key_lt hl).ne h)
    have hr : rep I p i = rep I p j := by
      unfold key at h
      rw [hc] at h
      exact Fin.ext (Nat.add_left_cancel h)
    rw [←rep_set I p i,hr,rep_set]
  · intro h
    have he : sameSet I p i = sameSet I p j := by simp [sameSet,h]
    have hr : rep I p i = rep I p j := by
      unfold rep
      congr
    rw [key,key,h,hr]

lemma key_le {i j : Fin n} (h : j ∈ requiresSet I p i) : key I p j ≤ key I p i := by
  rcases (req_subset h).eq_or_ssubset with he|hl
  · exact (eq_key.mpr he).le
  · exact (key_lt (card_lt_card hl)).le

def chainOrder (I : Subsets n → Prop) (p : Fin n → ℚ) : Order n :=
  (Tuple.sort (key I p)).symm

lemma increasing {i j : Fin n} (h : chainOrder I p i ≤ chainOrder I p j) :
    key I p i ≤ key I p j := by
  have h' := Tuple.monotone_sort (key I p) h
  simpa [chainOrder] using h'

theorem separating_prefix (hm : matroid I) (hp : Promised I p) {i j : Fin n}
    (h : key I p j < key I p i) :
    ∃ k ∈ tight I p (chainOrder I p), j ∈ pre (chainOrder I p) k ∧ i ∉ pre (chainOrder I p) k := by
  let L := univ.filter (fun a => key I p j < key I p a)
  let r := chainOrder I p
  have hn : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨b,hb,hb'⟩ := L.exists_min_image (fun a => (r a).val) hn
  have he (a : Fin n) : a ∈ pre r (r b).val ↔ key I p a ≤ key I p j := by
    rw [mem_pre]
    constructor
    · intro ha
      exact le_of_not_gt fun h' => ha.not_ge (hb' a (mem_filter.mpr ⟨mem_univ _,h'⟩))
    · intro ha
      have hh := lt_of_le_of_lt ha (mem_filter.mp hb).2
      exact lt_of_not_ge fun hl => hh.not_ge (increasing (Fin.le_def.mpr hl))
  refine ⟨(r b).val,mem_filter.mpr ⟨mem_range.mpr (by have := (r b).isLt; omega),?_⟩,
    (he j).mpr le_rfl,fun hi => h.not_ge ((he i).mp hi)⟩
  apply (tight_iff hm hp _).mpr
  intro a ha b' hb'
  exact (he b').mpr ((key_le hb').trans ((he a).mp ha))

end Polar
end
end BasisSampling.Program
