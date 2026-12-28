import MinimumProgram

/-! Equality and first-element queries for masks. The least index
is counted by testing which initial segments miss the set. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

namespace Mask
variable {S T : ∀ i, Subsets (f i)}

lemma equal (h : Mask O L x S) (k : Mask O L x T) (hx : Sized L x) :
    Gate O L x (fun i => decide (S i = T i)) := by
  let D := fun i => (S i \ T i) ∪ (T i \ S i)
  have he : Mask O L x D := by
    apply (h.dimension hx).vector hx (fun i t => decide (t ∈ D i))
    intro κ p j w hw hi hc
    have hu := (h.pull p hi).mem hw j hc
    have hv := (k.pull p hi).mem hw j hc
    apply (hu.two hv hw (fun a b => (a && !b) || (b && !a))).cong
    intro i; simp [D]
  apply ((he.any hx).map (!·)).cong
  intro i
  have hh : ¬(D i).Nonempty ↔ S i = T i := by
    constructor
    · intro hd
      ext t
      by_cases a : t ∈ S i <;> by_cases b : t ∈ T i <;> simp [a,b]
      · exact hd ⟨t,by simp [D,a,b]⟩
      · exact hd ⟨t,by simp [D,a,b]⟩
    · intro e; simp [D,e]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,hh]

lemma least (h : Mask O L x S) (hx : Sized L x) (he : ∀ i, (S i).Nonempty) :
    Unary O L x (fun i => ((S i).min' (he i)).val) := by
  have ht : Mask O L x (fun i => Iio ((S i).min' (he i))) := by
    apply (h.dimension hx).vector hx (fun i j => decide (j ∈ Iio ((S i).min' (he i))))
    intro κ p j w hw hi hc
    let B := fun i => (S (p i)).filter (fun k => k ≤ j i)
    have hh : Mask (fun i => O (p i)) (fun i => L (p i)) w B := by
      have u := h.pull p hi
      apply (u.dimension hw).vector hw (fun i k => decide (k ∈ B i))
      intro μ q k v hv hu hd
      have mb := (u.pull q hu).mem hv k hd
      have le : Gate (fun i => O (p (q i))) (fun i => L (p (q i))) v
          (fun i => decide (k i ≤ j (q i))) := hd.le ((hc.reindex q).after hu) hv
      apply (mb.two le hv (· && ·)).cong
      intro i; simp [B]
    apply ((hh.any hw).map (!·)).cong
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,mem_Iio]
    constructor
    · intro hb
      exact lt_of_not_ge (fun hle => hb ⟨_,mem_filter.mpr ⟨min'_mem _ _,hle⟩⟩)
    · rintro hj ⟨k,hk⟩
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
      exact (not_lt_of_ge ((min'_le _ _ h₁).trans h₂)) hj
  exact (ht.cardinal hx).congr (fun _ => Fin.card_Iio _)

end Mask
end
end BasisSampling.Program.Tape
