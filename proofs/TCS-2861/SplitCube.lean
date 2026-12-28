import EndpointLaw

/-! Disjoint groups of independent coordinates can be read as two
independent uniform points of lower dimensional cubes. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {a b : ℕ}

def split (e : Fin a ⊕ Fin b ≃ Fin n) (x : Vec n) : Vec a × Vec b :=
  (fun i => x (e (.inl i)),fun j => x (e (.inr j)))

lemma full_split (e : Fin a ⊕ Fin b ≃ Fin n) :
    MeasurePreserving (split e) volume (volume.prod volume) := by
  have ha := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm
  have hb := (volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin a ⊕ Fin b => ℝ)).symm
  exact hb.comp ha

lemma unit_split (e : Fin a ⊕ Fin b ≃ Fin n) :
    split e ⁻¹' (Binary.unit a ×ˢ Binary.unit b) = Binary.unit n := by
  ext x
  constructor
  · intro hx i _
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact hx.1 j trivial
    | inr j => exact hx.2 j trivial
  · exact fun h => ⟨fun i _ => h _ trivial,fun i _ => h _ trivial⟩

abbrev draws (n : ℕ) := volume.restrict (Binary.unit n)

theorem split_uniform (e : Fin a ⊕ Fin b ≃ Fin n) :
    MeasurePreserving (split e) (draws n) ((draws a).prod (draws b)) := by
  have h := (full_split e).restrict_preimage
    ((Binary.unit_measurable a).prod (Binary.unit_measurable b))
  rw [unit_split,←Measure.prod_restrict] at h
  exact h

theorem single_trial {A B : Set (Space ι)} (ha : IsCompact A) (hb : IsCompact B)
    {r : ℝ} (hr : 0 < r) {c : Space ι} {f g : Vec a → Space ι}
    (hf : MeasurePreserving f (draws a) (uniform A))
    (hg : MeasurePreserving g (draws a) (uniform (cube c r 0)))
    (e : Fin a ⊕ Fin a ≃ Fin n) :
    (draws n).real ((destination f g ∘ split e) ⁻¹' B) =
      transfer A B c r / (vol A * cubeVol ι r) := by
  have hm : Measurable (destination f g) :=
    (hf.measurable.comp measurable_fst).add (hg.measurable.comp measurable_snd)
  rw [←trial_probability ha hb hr hf hg]
  exact (split_uniform e).measureReal_preimage (hb.measurableSet.preimage hm).nullMeasurableSet

end
end Spacings
end BasisSampling.Geometry.Exact
