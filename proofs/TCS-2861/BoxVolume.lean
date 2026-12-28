import BoxRoom

/-! The box case by the weighted arithmetic and geometric mean
inequality on each side length. Degenerate sides are allowed. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

omit [Fintype ι] in
lemma blend_le (ha : 0 ≤ a) (hb : 0 ≤ b) {l u m v : Space ι} (h : l ≤ u) (k : m ≤ v) :
    blend a b l m ≤ blend a b u v :=
  fun i => add_le_add (mul_le_mul_of_nonneg_left (h i) ha) (mul_le_mul_of_nonneg_left (k i) hb)

lemma box_le (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    {l u m v : Space ι} (h : l ≤ u) (k : m ≤ v) :
    vol (Icc l u) ^ a * vol (Icc m v) ^ b ≤ vol (Icc (blend a b l m) (blend a b u v)) := by
  simp only [vol,measureReal_def, Real.volume_Icc_pi_toReal h,Real.volume_Icc_pi_toReal k,
    Real.volume_Icc_pi_toReal (blend_le ha hb h k)]
  rw [←Real.finsetProd_rpow _ _ (fun i _ => sub_nonneg.mpr (h i)),
    ←Real.finsetProd_rpow _ _ (fun i _ => sub_nonneg.mpr (k i)),
    ←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (h i)) _)
      (Real.rpow_nonneg (sub_nonneg.mpr (k i)) _)
  · intro i _
    refine (Real.geom_mean_le_arith_mean2_weighted ha hb
      (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (k i)) he).trans_eq ?_
    unfold blend
    ring

omit [Fintype ι] in
lemma spread_blend (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hs : spread A δ) (ht : spread B δ)
    {x y u v : Space ι} (hx : x ∈ A) (hy : y ∈ B) (hu : u ∈ A) (hv : v ∈ B) (i : ι) :
    blend a b x y i - blend a b u v i ≤ δ := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (hs x hx u hu i) ha)
    (mul_le_mul_of_nonneg_left (ht y hy v hv i) hb)
  rw [←add_mul,he,one_mul] at h
  unfold blend
  linarith

lemma small_room (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hd : 0 ≤ δ)
    (hn : A.Nonempty) (hm : B.Nonempty) (hs : spread A δ) (ht : spread B δ)
    (hr : Room a b δ A B C) {z : Space ι}
    (hl : ∀ i, ∃ u ∈ A, ∃ v ∈ B, blend a b u v i ≤ z i)
    (hu : ∀ i, ∃ u ∈ A, ∃ v ∈ B, z i ≤ blend a b u v i) : z ∈ C := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hm
  refine hr x hx y hy z ?_ hl hu
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hd]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  obtain ⟨p,hp,q,hq,h₁⟩ := hl i
  obtain ⟨u,hU,v,hV,h₂⟩ := hu i
  constructor
  · linarith [spread_blend ha hb he hs ht hx hy hp hq i]
  · linarith [spread_blend ha hb he hs ht hU hV hx hy i]

theorem small_sets (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hd : 0 ≤ δ)
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (hn : A.Nonempty) (hm : B.Nonempty) (hs : spread A δ) (ht : spread B δ)
    (hr : Room a b δ A B C) : vol A ^ a * vol B ^ b ≤ vol C := by
  obtain ⟨l,u,h,ha',hl,hu⟩ := bounds_box hA hn
  obtain ⟨m,v,k,hb',hm',hv⟩ := bounds_box hB hm
  have h₁ := measureReal_mono (μ:=volume) ha' isCompact_Icc.measure_ne_top
  have h₂ := measureReal_mono (μ:=volume) hb' isCompact_Icc.measure_ne_top
  refine le_trans (mul_le_mul (Real.rpow_le_rpow measureReal_nonneg h₁ ha)
    (Real.rpow_le_rpow measureReal_nonneg h₂ hb) (Real.rpow_nonneg measureReal_nonneg _)
    (Real.rpow_nonneg measureReal_nonneg _)) ((box_le ha hb he h k).trans ?_)
  apply measureReal_mono _ hC.measure_ne_top
  intro z hz
  apply small_room ha hb he hd hn hm hs ht hr
  · intro i
    obtain ⟨x,hx,he₁⟩ := hl i
    obtain ⟨y,hy,he₂⟩ := hm' i
    refine ⟨x,hx,y,hy,?_⟩
    rw [blend,he₁,he₂]
    exact hz.1 i
  · intro i
    obtain ⟨x,hx,he₁⟩ := hu i
    obtain ⟨y,hy,he₂⟩ := hv i
    refine ⟨x,hx,y,hy,?_⟩
    rw [blend,he₁,he₂]
    exact hz.2 i

end
end BasisSampling.Geometry
