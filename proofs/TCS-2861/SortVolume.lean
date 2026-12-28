import Spacings

/-! Sorting a uniform point of the cube. Every prescribed order
of its coordinates has a congruent region, and different orders
overlap only on equality hyperplanes. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ}

def arrange (x : Vec n) := x ∘ Tuple.sort x

lemma sorted_set (s : Set (Vec n)) :
    arrange ⁻¹' s = ⋃ p : Equiv.Perm (Fin n), {x | Monotone (x ∘ p) ∧ x ∘ p ∈ s} := by
  ext x
  constructor
  · intro hx
    exact Set.mem_iUnion.mpr ⟨Tuple.sort x,Tuple.monotone_sort x,hx⟩
  · intro hx
    obtain ⟨p,hp,hs⟩ := Set.mem_iUnion.mp hx
    rw [Tuple.comp_sort_eq_comp_iff_monotone.mpr hp] at hs
    exact hs

lemma monotone_set (p : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Vec n | Monotone (x ∘ p)} := by
  have he : {x : Vec n | Monotone (x ∘ p)} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x (p i) ≤ x (p j)} := by
    ext x; simp [Monotone]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (isClosed_le (show Continuous fun x : Vec n => x (p i) from continuous_apply _) (show Continuous fun x : Vec n => x (p j) from continuous_apply _)).measurableSet

lemma shuffle (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Vec n => x ∘ p) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) p).symm

lemma arrange_measurable : Measurable (arrange (n:=n)) := by
  intro s hs
  rw [sorted_set]
  exact MeasurableSet.iUnion fun p => (monotone_set p).inter (hs.preimage (shuffle p).measurable)

lemma ordered_measurable (n : ℕ) : MeasurableSet (ordered n) := by
  exact measurableSet_Icc.inter (monotone_set (Equiv.refl _))

lemma closed_perm (x : Vec n) (p : Equiv.Perm (Fin n)) :
    x ∘ p ∈ closed n ↔ x ∈ closed n := by
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨fun i => by simpa using (show 0 ≤ x (p (p.symm i)) from hl (p.symm i)),
      fun i => by simpa using (show x (p (p.symm i)) ≤ 1 from hu (p.symm i))⟩
  · exact fun h => ⟨fun i => h.1 (p i),fun i => h.2 (p i)⟩

def sector (s : Set (Vec n)) (p : Equiv.Perm (Fin n)) :=
  (fun x : Vec n => x ∘ p) ⁻¹' (ordered n ∩ s)

lemma sectors (s : Set (Vec n)) :
    closed n ∩ (arrange ⁻¹' s) = ⋃ p, sector s p := by
  rw [sorted_set,Set.inter_iUnion]
  apply Set.iUnion_congr
  intro p
  ext x
  simp only [sector,Set.mem_preimage,Set.mem_inter_iff,ordered,Set.mem_ofPred_eq,
    closed_perm,and_assoc]

lemma separate (s : Set (Vec n)) {p q : Equiv.Perm (Fin n)} (hp : p ≠ q) :
    AEDisjoint volume (sector s p) (sector s q) := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hp (Equiv.ext h)
  have he : (fun x : Vec n => x (p i)) ≠ (fun x : Vec n => x (q i)) := by
    intro h
    have hh := congrFun h (fun j => if p i = j then 1 else 0)
    simp [hi] at hh
  have ht := Aff.no_tie (.proj _) (.proj _) he
  rw [ae_iff] at ht
  apply measure_mono_null _ ht
  intro x hx hn
  have hh : x ∘ p = x ∘ q := Tuple.unique_monotone hx.1.1.2 hx.2.1.2
  exact hn (congrFun hh i)

theorem sorted_volume {s : Set (Vec n)} (hs : MeasurableSet s) :
    volume (closed n ∩ (arrange ⁻¹' s)) =
      (Fintype.card (Equiv.Perm (Fin n)):ENNReal) * volume (ordered n ∩ s) := by
  have hm := (ordered_measurable n).inter hs
  rw [sectors,measure_iUnion₀ (fun _ _ h => separate s h)
    (fun p => (hm.preimage (shuffle p).measurable).nullMeasurableSet),tsum_fintype]
  have h (p) : volume (sector s p) = volume (ordered n ∩ s) :=
    (shuffle p).measure_preimage hm.nullMeasurableSet
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end Spacings
end BasisSampling.Geometry.Exact
