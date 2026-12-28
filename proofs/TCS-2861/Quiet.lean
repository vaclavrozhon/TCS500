import CubeOverlap

/-! A cut separates the cores of the two regions. The sets of points
with small crossing probability are closed up before using expansion,
so no regularity of the crossing probability is needed here. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}
variable {r ρ : ℝ} {c : Space ι} {U V : Set (Space ι)}

def quiet (A V : Set (Space ι)) (c : Space ι) (r : ℝ) :=
  {x ∈ A | vol (cube c r x ∩ V) ≤ cubeVol ι r / 4}

theorem quiet_apart (hU : IsCompact U) (hV : IsCompact V)
    (hr : 0 < r) (hs : ρ ≤ 2*r) (h : (Fintype.card ι:ℝ) * ρ ≤ r/2)
    (hc : ∀ x ∈ A, cube c r x ⊆ U ∪ V) {x y : Space ι}
    (hx : x ∈ quiet A V c r) (hy : y ∈ quiet B U c r) :
    ∃ i, ρ < |y i - x i| := by
  by_contra hn
  push Not at hn
  have he : cube c r x ∩ cube c r y ⊆ (cube c r x ∩ V) ∪ (cube c r y ∩ U) := by
    intro z hz
    rcases hc x hx.1 hz.1 with h|h
    · exact Or.inr ⟨hz.2,h⟩
    · exact Or.inl ⟨hz.1,h⟩
  have hm := (((cube_compact c r x).inter hV).union ((cube_compact c r y).inter hU)).measure_ne_top
    (μ:=volume)
  have hl := (overlap hr hs h c hn).trans ((measureReal_mono he hm).trans (measureReal_union_le _ _))
  change 3/4 * cubeVol ι r ≤ vol (cube c r x ∩ V) + vol (cube c r y ∩ U) at hl
  linarith [hx.2,hy.2,cube_pos ι hr]

theorem closure_apart (h : ∀ x ∈ A, ∀ y ∈ B, ∃ i, ρ < |y i - x i|)
    {t : ℝ} (ht : t < ρ) (x : Space ι) (hx : x ∈ closure A)
    (y : Space ι) (hy : y ∈ closure B) : ∃ i, t < |y i - x i| := by
  let S := {z : Space ι × Space ι | ∃ i, ρ ≤ |z.2 i - z.1 i|}
  have hs : IsClosed S := by
    unfold S
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
      (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)).abs
  have hu : A ×ˢ B ⊆ S := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain ⟨i,hi⟩ := h u hu v hv
    exact ⟨i,hi.le⟩
  have hm : (x,y) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  obtain ⟨i,hi⟩ := closure_minimal hu hs hm
  exact ⟨i,ht.trans_le hi⟩

theorem quiet_volumes (hU : IsCompact U) (hV : IsCompact V)
    (hr : 0 < r) (hs : ρ ≤ 2*r) (h : (Fintype.card ι:ℝ) * ρ ≤ r/2)
    (hc : ∀ x ∈ A, cube c r x ⊆ U ∪ V)
    (hC : IsCompact C) (hp : 0 < vol C) (ha : A ⊆ C) (hb : B ⊆ C) (hv : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, ∀ i, y i - x i ≤ 4)
    (h₀ : 0 < b) (h₁ : b < 1) (ht : 4*b < ρ) :
    let l := vol (closure (quiet A V c r))
    let u := vol (closure (quiet B U c r))
    l + u + b/2 * min l u ≤ vol C := by
  have hx : quiet A V c r ⊆ C := fun _ hz => ha hz.1
  have hy : quiet B U c r ⊆ C := fun _ hz => hb hz.1
  exact separated_sets (hC.closure_of_subset hx) (hC.closure_of_subset hy) hC hp
    (closure_minimal hx hC.isClosed) (closure_minimal hy hC.isClosed) hv hd
    (closure_apart (fun _ hx _ hy => quiet_apart hU hV hr hs h hc hx hy) ht) h₀ h₁

end
end BasisSampling.Geometry
