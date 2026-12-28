import RationalForms

/-! A rational region is specified by finitely many weak affine
inequalities. At any two distinct affine endpoints, the set of
parameters giving the same height is null. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

def Region (A : Set (Space ι)) : Prop :=
  ∃ L : Finset (Form ι), (∀ f ∈ L, Aff f) ∧ ∀ x, x ∈ A ↔ ∀ f ∈ L, 0 ≤ f x

variable {A B : Set (Space ι)} {f g : Form ι}
lemma Region.preimage (ha : Region A) (v : Space κ → Space ι) (hv : ∀ i, Aff (fun y => v y i)) :
    Region (v ⁻¹' A) := by
  obtain ⟨L,hL,hA⟩ := ha
  refine ⟨L.image (fun f y => f (v y)),?_,?_⟩
  · intro l hl
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
    exact (hL f hf).subst v hv
  · intro y
    simp [hA]

lemma Region.inter (ha : Region A) (hb : Region B) : Region (A ∩ B) := by
  obtain ⟨L,hL,hA⟩ := ha
  obtain ⟨R,hR,hB⟩ := hb
  refine ⟨L ∪ R,?_,?_⟩
  · intro f hf
    exact (Finset.mem_union.mp hf).elim (hL f) (hR f)
  · intro x
    simp only [Set.mem_inter_iff,hA,hB,Finset.mem_union]
    grind

lemma Region.half (hf : Aff f) : Region {x | 0 ≤ f x} :=
  ⟨{f},by simpa using hf,by simp⟩

lemma Region.all [Fintype κ] {P : κ → Set (Space ι)} (h : ∀ j, Region (P j)) :
    Region (⋂ j, P j) := by
  choose L hL hP using h
  refine ⟨Finset.univ.biUnion L,?_,?_⟩
  · intro f hf
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hf
    exact hL j _ hj
  · intro x
    simp [hP]
    grind

lemma Aff.linear (h : Aff f) : ∃ L : Space ι →ₗ[ℝ] ℝ, ∀ x, f x = L x + f 0 := by
  induction h with
  | const _ => exact ⟨0,by simp⟩
  | proj i => exact ⟨LinearMap.proj i,by simp⟩
  | @add f g _ _ ih ih' =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨R,hR⟩ := ih'
    refine ⟨L+R,fun x => ?_⟩
    dsimp only
    rw [hL x,hR x,LinearMap.add_apply]
    ring
  | @mul c f _ _ ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨c • L,fun x => ?_⟩
    dsimp only
    rw [hL x,LinearMap.smul_apply,smul_eq_mul,mul_add]

lemma Aff.null [Fintype ι] (h : Aff f) (hn : ∃ x, f x ≠ 0) :
    volume {x | f x = 0} = 0 := by
  by_cases he : ∃ z, f z = 0
  · obtain ⟨z,hz⟩ := he
    obtain ⟨L,hL⟩ := h.linear
    rw [←measure_preimage_add_right volume z]
    have eq (x) : f (x+z) = L x := by rw [hL,map_add,add_assoc,←hL,hz,add_zero]
    have hu : (fun x => x+z) ⁻¹' {x | f x = 0} = (LinearMap.ker L : Set (Space ι)) := by
      ext x
      simp only [Set.mem_preimage,mem_ofPred_eq,eq,SetLike.mem_coe,LinearMap.mem_ker]
    rw [hu]
    apply Measure.addHaar_submodule
    intro ht
    obtain ⟨x,hx⟩ := hn
    have hh : x-z ∈ LinearMap.ker L := by rw [ht]; exact Submodule.mem_top
    exact hx (by simpa [sub_add_cancel] using (eq (x-z)).trans (LinearMap.mem_ker.mp hh))
  · have hh : {x | f x = 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => he ⟨x,hx⟩
    rw [hh,measure_empty]

lemma Aff.no_tie [Fintype ι] (hf : Aff f) (hg : Aff g) (hne : f ≠ g) :
    ∀ᵐ x ∂volume, f x ≠ g x := by
  have hn : ∃ x, f x - g x ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact ⟨x,sub_ne_zero.mpr hx⟩
  rw [ae_iff]
  simpa [sub_eq_zero] using (hf.sub hg).null hn

end Exact
end
end BasisSampling.Geometry
