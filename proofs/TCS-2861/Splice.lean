import BlockTree

/-! A piece of an order can be represented on the original ground set:
keep everything outside the interval at its reference position. At a
tight position two compatible orders have the same set of predecessors,
so their left and right intervals can be spliced without collisions. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pieces
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {a b k : ℕ}

lemma side (σ : Admissible I p r) (hk : k ∈ tight I p r) (i : Fin n) :
    (σ.val i).val < k ↔ (r i).val < k := by
  rw [←mem_pre,σ.property k hk,mem_pre]

def cutAt (r σ τ : Order n) (k : ℕ) (i : Fin n) :=
  if (r i).val < k then σ i else τ i

lemma inj (σ τ : Admissible I p r) (hk : k ∈ tight I p r) :
    Function.Injective (cutAt r σ.val τ.val k) := by
  intro i j h
  unfold cutAt at h
  split_ifs at h with hi hj hj
  · exact σ.val.injective h
  · exact (hj ((side τ hk j).mp (h ▸ (side σ hk i).mpr hi))).elim
  · exact (hi ((side τ hk i).mp (h.symm ▸ (side σ hk j).mpr hj))).elim
  · exact τ.val.injective h

def splice (hk : k ∈ tight I p r) (σ τ : Admissible I p r) : Order n :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj σ τ hk))

lemma value (hk : k ∈ tight I p r) (σ τ : Admissible I p r) (i : Fin n) :
    splice hk σ τ i = if (r i).val < k then σ.val i else τ.val i := rfl

lemma small (hk : k ∈ tight I p r) (σ τ : Admissible I p r) {l : ℕ} (h : l ≤ k) :
    pre (splice hk σ τ) l = pre σ.val l := by
  ext i
  rw [mem_pre,mem_pre,value]
  split
  · rfl
  · have u := side σ hk i
    have v := side τ hk i
    omega

lemma large (hk : k ∈ tight I p r) (σ τ : Admissible I p r) {l : ℕ} (h : k ≤ l) :
    pre (splice hk σ τ) l = pre τ.val l := by
  ext i
  rw [mem_pre,mem_pre,value]
  split
  · have u := side σ hk i
    have v := side τ hk i
    omega
  · rfl

def merge (hk : k ∈ tight I p r) (σ τ : Admissible I p r) : Admissible I p r :=
  ⟨splice hk σ τ, by
    intro l hl
    rcases le_total l k with e|e
    · exact (small hk σ τ e).trans (σ.property l hl)
    · exact (large hk σ τ e).trans (τ.property l hl)⟩

abbrev Segment (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :=
  {σ : Admissible I p r // ∀ i, (r i).val < a ∨ b ≤ (r i).val → σ.val i = r i}

def front (hk : k ∈ tight I p r) (σ : Segment I p r a b) : Segment I p r a k :=
  ⟨merge hk σ.val (BitsDraw.ref I p r),by
    intro i hi
    rw [show (merge hk _ _).val i = _ from value hk σ.val (BitsDraw.ref I p r) i]
    split
    · exact σ.property i (Or.inl (by omega))
    · rfl⟩

def back (hk : k ∈ tight I p r) (σ : Segment I p r a b) : Segment I p r k b :=
  ⟨merge hk (BitsDraw.ref I p r) σ.val,by
    intro i hi
    rw [show (merge hk _ _).val i = _ from value hk (BitsDraw.ref I p r) σ.val i]
    split
    · rfl
    · exact σ.property i (Or.inr (by omega))⟩

def combine (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r) (u : Segment I p r a k) (v : Segment I p r k b) :
    Segment I p r a b :=
  ⟨merge hk u.val v.val,by
    intro i hi
    rw [show (merge hk _ _).val i = _ from value hk u.val v.val i]
    split
    · exact u.property i (by omega)
    · exact v.property i (by omega)⟩

def splitAt (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r) :
    Segment I p r a b ≃ Segment I p r a k × Segment I p r k b where
  toFun σ := (front hk σ,back hk σ)
  invFun x := combine ha hb hk x.1 x.2
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change splice hk (front hk σ).val (back hk σ).val i = σ.val.val i
    rw [value]
    by_cases h : (r i).val < k
    · rw [if_pos h]
      exact (value hk _ _ i).trans (if_pos h)
    · rw [if_neg h]
      exact (value hk _ _ i).trans (if_neg h)
  right_inv x := by
    rcases x with ⟨u,v⟩
    refine Prod.ext ?_ ?_ <;> apply Subtype.ext <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i
    · change splice hk (combine ha hb hk u v).val (BitsDraw.ref I p r) i = u.val.val i
      rw [value]
      by_cases h : (r i).val < k
      · rw [if_pos h]
        exact (value hk _ _ i).trans (if_pos h)
      · rw [if_neg h]
        exact (u.property i (Or.inr (by omega))).symm
    · change splice hk (BitsDraw.ref I p r) (combine ha hb hk u v).val i = v.val.val i
      rw [value]
      by_cases h : (r i).val < k
      · rw [if_pos h]
        exact (v.property i (Or.inl h)).symm
      · rw [if_neg h]
        exact (value hk _ _ i).trans (if_neg h)

end Pieces
end
end BasisSampling.Program
