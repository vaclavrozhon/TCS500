import CellCover

/-! Any inversion between two compatible orders lies inside one
block in each order. At a score vector with no free tie, sorting is
therefore unique, even when scores jump at the fixed positions. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma between_free (σ υ : Admissible I p r) {i j : Fin n} (h : υ.val j < υ.val i)
    {k : ℕ} (a : (σ.val i).val < k) (b : k ≤ (σ.val j).val) : k ∈ free I p r := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (by have := (σ.val j).isLt; omega),?_⟩
  intro hk
  have hi := (Pieces.side υ hk i).mpr ((Pieces.side σ hk i).mp a)
  have hj := (Pieces.side σ hk j).mpr ((Pieces.side υ hk j).mp
    (lt_trans (Fin.lt_def.mp h) hi))
  exact hj.not_ge b

lemma sorted_le (σ : Admissible I p r) (y : Score n) (h : ∀ j, 0 ≤ gaps σ y j)
    {a b : ℕ} (hab : a ≤ b) (hf : ∀ k, a < k → k ≤ b → k ∈ free I p r) :
    pos σ.val y b ≤ pos σ.val y a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine le_trans ?_ (ih (fun k hk hk' => hf k hk (by omega)))
    exact sub_nonneg.mp (h ⟨b+1,hf (b+1) (by omega) le_rfl⟩)

lemma sorted_lt (σ : Admissible I p r) (y : Score n) (h : ∀ j, 0 < gaps σ y j)
    {a b : ℕ} (hab : a < b) (hf : ∀ k, a < k → k ≤ b → k ∈ free I p r) :
    pos σ.val y b < pos σ.val y a := by
  have hl : pos σ.val y b < pos σ.val y (b-1) := sub_pos.mp (h ⟨b,hf b hab le_rfl⟩)
  exact lt_of_lt_of_le hl (sorted_le σ y (fun j => (h j).le) (by omega)
    (fun k hk hk' => hf k hk (by omega)))

@[simp] lemma at_pos (σ : Order n) (y : Score n) (i : Fin n) :
    pos σ y (σ i).val = y i := by
  simp [pos]

theorem sort_unique (σ υ : Admissible I p r) (y : Score n)
    (hσ : ∀ j, 0 < gaps σ y j) (hυ : ∀ j, 0 ≤ gaps υ y j) : σ = υ := by
  have h (i j : Fin n) (hij : σ.val i < σ.val j) : υ.val i < υ.val j := by
    rcases lt_trichotomy (υ.val i) (υ.val j) with hh|hh|hh
    · exact hh
    · exact False.elim (hij.ne (congrArg σ.val (υ.val.injective hh)))
    · have h₁ := sorted_lt σ y hσ (Fin.lt_def.mp hij)
        (fun _ a b => between_free σ υ hh a b)
      have h₂ := sorted_le υ y hυ (Fin.lt_def.mp hh).le
        (fun _ a b => between_free υ σ hij a b)
      rw [at_pos,at_pos] at h₁ h₂
      exact False.elim (h₁.not_ge h₂)
  have hm : StrictMono (fun i => υ.val (σ.val.symm i)) := by
    intro i j hij
    apply h
    simpa
  apply Subtype.ext
  ext i
  have he := congrFun hm.eq_id (σ.val i)
  simpa using congrArg Fin.val he.symm

end Polar
end
end BasisSampling.Program
