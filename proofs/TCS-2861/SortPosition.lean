import SlackProgram

/-! The exact position in a stable sort is the number of smaller
keys, with ties broken by the original index. This handles repeated
coordinates and equal integer scores. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Mask.cardinal {S : ∀ i, Subsets (f i)} (h : Mask O L x S) (hx : Sized L x) :
    Unary O L x (fun i => (S i).card) := by
  have ha : Natural O L x (fun i => (S i).card) := (h.count hx).2
  exact Computes.smallNat ha hx ((h.dimension hx).short.below
    (fun i => by simpa using (S i).card_le_univ))

lemma card_position {n : ℕ} (σ : Order n) (i : Fin n) :
    (pre σ (σ i).val).card = (σ i).val := by
  have e : (pre σ (σ i).val).image σ = Iio (σ i) := by
    ext j
    rw [mem_image,mem_Iio]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact mem_pre.mp hk
    · intro hj
      exact ⟨σ.symm j,mem_pre.mpr (by rw [Equiv.apply_symm_apply]; exact hj),
        σ.apply_symm_apply j⟩
  rw [←card_image_of_injective _ σ.injective,e,Fin.card_Iio]

lemma earlier {n : ℕ} {α : Type} [LinearOrder α] (a : Fin n → α) (j k : Fin n) :
    (Tuple.sort a).symm j < (Tuple.sort a).symm k ↔
      a j < a k ∨ (a j = a k ∧ j < k) := by
  have hh := (Tuple.eq_sort_iff (f:=a) (σ:=Tuple.sort a)).mp rfl
  have hs : ∀ u v, (Tuple.sort a).symm u < (Tuple.sort a).symm v →
      a u < a v ∨ (a u = a v ∧ u < v) := by
    intro u v hu
    have le : a u ≤ a v := by simpa using hh.1 hu.le
    rcases le.eq_or_lt with h|h
    · exact Or.inr ⟨h,by simpa using hh.2 _ _ hu (by simpa using h)⟩
    exact Or.inl h
  refine ⟨hs j k,fun h => ?_⟩
  by_contra ht
  rcases (le_of_not_gt ht).eq_or_lt with e|e
  · have := (Tuple.sort a).symm.injective e
    subst k; simp at h
  rcases hs _ _ e with e|⟨he,hk⟩
  · exact (not_lt_of_ge (h.elim (fun t => t.le) (fun t => t.1.le))) e
  · rw [he] at h
    exact (not_lt_of_ge hk.le) (by simpa using h)

def Positions (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (σ : ∀ i, Order (f i)) :=
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (σ (p i) (j i)).val)

end
end BasisSampling.Program.Tape
