import SplitCube

/-! The labeling rule may break boundary ties in any way. Outside
all the tiles the proposal is rejected. This identifies every
off-diagonal probability without a rounding convention on a face. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {α : Type} {K : α → Set (Space ι)} {i j : α} {y : Space ι}
    {r : ℝ} {c : Space ι} {f : Vec n → Space ι}

def Select (K : α → Set (Space ι)) (i : α) (y : Space ι) (a : α) : Prop :=
  (a ≠ i → y ∈ K a) ∧ (∀ j, y ∈ K j → y ∈ K a)

def KernelTrial (K : α → Set (Space ι)) (i : α) (c : Space ι) (r : ℝ)
    (f : Vec n → Space ι) : Prop :=
  ∀ B, IsCompact B → (draws n).real (f ⁻¹' B) =
    transfer (K i) B c r / (vol (K i) * cubeVol ι r)

lemma no_overlap (hK : Tiles K) (h : KernelTrial K i c r f)
    {k : α} (hj : j ≠ k) : ∀ᵐ x ∂draws n, f x ∈ K j → f x ∉ K k := by
  have hc := (hK.compact j).inter (hK.compact k)
  have hz : volume (K j ∩ K k) = 0 := hK.separate hj
  have he : productVolume ι (K i ×ˢ (K j ∩ K k)) = 0 := by
    rw [productVolume,Measure.prod_prod,hz,mul_zero]
  have z : productVolume ι (pairs (K i) (K j ∩ K k) c r) = 0 :=
    measure_mono_null Set.inter_subset_left he
  have hh := h _ hc
  rw [transfer,measureReal_def,measureReal_def,z,ENNReal.toReal_zero,zero_div] at hh
  have hn : draws n (f ⁻¹' (K j ∩ K k)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (Set.subset_univ _))
    rw [draws,Measure.restrict_apply_univ,Binary.unit_measure]
    exact ENNReal.one_ne_top
  rw [ae_iff]
  apply measure_mono_null _ ((ENNReal.toReal_eq_zero_iff _).mp hh |>.resolve_right hn)
  intro x hx
  by_contra ht
  exact hx fun h1 h2 => ht ⟨h1,h2⟩

theorem label_probability [Fintype α] (hK : Tiles K) (h : KernelTrial K i c r f)
    {a : Vec n → α} (ha : ∀ x, Select K i (f x) (a x)) (hij : i ≠ j) :
    (draws n).real {x | a x = j} = transfer (K i) (K j) c r / (vol (K i) * cubeVol ι r) := by
  rw [←h _ (hK.compact j),measureReal_def,measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hz : ∀ᵐ x ∂draws n, ∀ k, j ≠ k → f x ∈ K j → f x ∉ K k := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hj : j ≠ k
    · exact (no_overlap hK h hj).mono fun _ hv _ => hv
    · exact Filter.Eventually.of_forall fun _ h' => (hj h').elim
  filter_upwards [hz] with x hx
  apply propext
  change a x = j ↔ f x ∈ K j
  constructor
  · intro he
    rw [←he]
    exact (ha x).1 (he.symm ▸ hij.symm)
  · intro hy
    by_contra hn
    exact hx (a x) (Ne.symm hn) hy ((ha x).2 j hy)

end
end Spacings
end BasisSampling.Geometry.Exact
