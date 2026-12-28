import BoxVolume

/-! Compactness provides finitely many coordinate cuts. If a pair
of points is far apart, at least one cut separates them strictly.
In either closed half the cut that was just used can be deleted. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def Separates (D : Finset (ι × ℝ)) (A : Set (Space ι)) (δ : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, (∃ i, δ < x i - y i) → ∃ q ∈ D, y q.1 < q.2 ∧ q.2 < x q.1

variable {D : Finset (ι × ℝ)} {q : ι × ℝ}
omit [Fintype ι] in
lemma Separates.mono (h : Separates D A δ) (hs : B ⊆ A) : Separates D B δ :=
  fun x hx y hy => h x (hs hx) y (hs hy)

omit [Fintype ι] in
lemma done_spread (h : Separates ∅ A δ) : spread A δ := by
  intro x hx y hy i
  exact le_of_not_gt fun h' => by
    obtain ⟨q,hq,_⟩ := h x hx y hy ⟨i,h'⟩
    exact Finset.notMem_empty _ hq

omit [Fintype ι] in
lemma drop_left (h : Separates (insert q D) A δ) : Separates D (lower A q.1 q.2) δ := by
  intro x hx y hy hxy
  obtain ⟨p,hp,h₁,h₂⟩ := h x hx.1 y hy.1 hxy
  have hn : p ≠ q := by
    intro he
    subst p
    exact h₂.not_ge hx.2
  exact ⟨p,(Finset.mem_insert.mp hp).resolve_left hn,h₁,h₂⟩

omit [Fintype ι] in
lemma drop_right (h : Separates (insert q D) A δ) : Separates D (upper A q.1 q.2) δ := by
  intro x hx y hy hxy
  obtain ⟨p,hp,h₁,h₂⟩ := h x hx.1 y hy.1 hxy
  have hn : p ≠ q := by
    intro he
    subst p
    exact h₁.not_ge hy.2
  exact ⟨p,(Finset.mem_insert.mp hp).resolve_left hn,h₁,h₂⟩

theorem finite_cuts (hA : IsCompact A) (hd : 0 < δ) :
    ∃ D, Separates D A δ := by
  let G := {z : Space ι × Space ι | ∀ i, z.1 i - z.2 i < δ}
  let U := fun p : ι × ℝ => {z : Space ι × Space ι | z.2 p.1 < p.2 ∧ p.2 < z.1 p.1}
  have hg : IsOpen G := by
    unfold G
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd))
      continuous_const
  have ho (p : ι × ℝ) : IsOpen (U p) := by
    unfold U
    rw [Set.ofPred_and]
    exact (isOpen_lt ((continuous_apply p.1).comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_apply p.1).comp continuous_fst))
  have hs : (A ×ˢ A) ∩ Gᶜ ⊆ ⋃ p, U p := by
    intro z hz
    have hn : ¬∀ i, z.1 i - z.2 i < δ := hz.2
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨t,ht,ht'⟩ := exists_between (sub_pos.mp (lt_of_lt_of_le hd hi))
    exact mem_iUnion.mpr ⟨(i,t),ht,ht'⟩
  obtain ⟨D,hD⟩ := ((hA.prod hA).inter_right hg.isClosed_compl).elim_finite_subcover U ho hs
  refine ⟨D,?_⟩
  rintro x hx y hy ⟨i,hi⟩
  have h : (x,y) ∈ (A ×ˢ A) ∩ Gᶜ := ⟨⟨hx,hy⟩,fun e => hi.not_ge (e i).le⟩
  obtain ⟨q,hq,hxy⟩ := mem_iUnion₂.mp (hD h)
  exact ⟨q,hq,hxy⟩

end
end BasisSampling.Geometry
