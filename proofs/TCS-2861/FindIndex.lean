import DetProgram

/-! Counting a computable subset of an initial interval, and finding
a bounded index known to be uniquely characterized by a test. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Unary.filtered (hf : Unary O L x f) (hx : Sized L x)
    (A : ι → Finset ℕ) (sub : ∀ i, A i ⊆ range (f i))
    (test : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w
        (fun i => decide ((j i).val ∈ A (p i)))) :
    Unary O L x (fun i => (A i).card) := by
  let S := fun i => univ.filter (fun j : Fin (f i) => j.val ∈ A i)
  have h : Mask O L x S := by
    apply hf.vector hx (fun i j => decide (j ∈ S i))
    intro κ p j w hw hi hc
    exact (test p j hw hi hc).cong (by intro i; simp [S])
  apply (h.cardinal hx).congr
  intro i
  have he : (S i).image Fin.val = A i := by
    ext k
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_filter.mp hj).2
    · intro hk
      exact ⟨⟨k,mem_range.mp (sub i hk)⟩,by simp [S,hk],rfl⟩
  rw [←he,card_image_of_injective _ Fin.val_injective]

lemma Unary.locate (hf : Unary O L x f) (hx : Sized L x)
    (a : ∀ i, Fin (f i))
    (test : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => decide (j i = a (p i)))) :
    Unary O L x (fun i => (a i).val) := by
  have h : Mask O L x (fun i => {a i}) := by
    apply hf.vector hx (fun i j => decide (j ∈ ({a i} : Finset _)))
    intro κ p j w hw hi hc
    exact (test p j hw hi hc).cong (by intro i; simp)
  apply (h.least hx (fun _ => singleton_nonempty _)).congr
  intro i; simp

lemma Positions.inverse {σ : ∀ i, Order (f i)} (h : Positions O L x σ)
    (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i))
    (ha : Unary O L x (fun i => (a i).val)) :
    Unary O L x (fun i => ((σ i).symm (a i)).val) := by
  apply hn.locate hx (fun i => (σ i).symm (a i))
  intro κ p j w hw hi hc
  apply ((h p j hw hi hc).equal ((ha.reindex p).after hi) hw).cong
  intro i
  simp [Fin.val_inj,Equiv.eq_symm_apply]
end
end BasisSampling.Program.Tape
