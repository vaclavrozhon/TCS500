import FiberMoment

/-! Fubini with the head coordinate first, followed by dimension
reduction for a polynomial times a power of the head coordinate. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

def RationalMoments (ι : Type) [Fintype ι] :=
  ∀ P : Set (Space ι), Region P → IsCompact P →
    ∀ f : Form ι, Poly f → RatVal (∫ x in P, f x)

variable {P : Set (Vec (n+1))}

lemma continuous_put (y : Vec n) : Continuous (fun t => put t y) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simp; exact continuous_id
  | succ i => simp; exact continuous_const

lemma fubini_head (hc : IsCompact P) {f : Form (Fin (n+1))} (hf : Continuous f) :
    (∫ x in P, f x) = ∫ y, ∫ t in slice P y, f (put t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hm : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he (t : ℝ) (y : Vec n) : e (t,y) = put t y := by
    funext j
    unfold e
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_zero]
    rfl
  have hi : Integrable (P.indicator f) :=
    (hf.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet
  have hj := hm.integrable_comp_of_integrable hi
  rw [←integral_indicator hc.measurableSet,←hm.integral_comp' (P.indicator f)]
  refine (integral_prod_symm (P.indicator f ∘ e) hj).trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hs : MeasurableSet (slice P y) := hc.measurableSet.preimage (continuous_put y).measurable
  dsimp only
  rw [←integral_indicator hs]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  by_cases hx : put t y ∈ P <;> simp [Function.comp_apply,he,indicator,slice,hx]

lemma boundary_poly {g f : Form (Fin n)} (hg : Poly g) (hf : Aff f) (k : ℕ) :
    Poly (fun y => (f y)^(k+1)/((k:ℝ)+1) * g y) := by
  simp only [div_eq_mul_inv]
  exact ((Poly.pow (.aff hf) _).mul (.aff (.const (((RatVal.nat k).add .one).inv)))).mul hg

lemma boundary_integrable (hc : IsCompact P) {g f : Form (Fin n)} (hg : Poly g)
    (hf : Aff f) (k : ℕ) : Integrable (boundaryTerm P k g f) :=
  ((boundary_poly hg hf k).cont.continuousOn.integrableOn_compact
    (graph_compact hc hf)).integrable_indicator (graph_compact hc hf).measurableSet

lemma sum_rational (ih : RationalMoments (Fin n)) (hp : Region P) (hc : IsCompact P)
    {g : Form (Fin n)} (hg : Poly g) (k : ℕ) {L : Finset (Form (Fin n))}
    (hL : ∀ f ∈ L, Aff f) :
    RatVal (∫ y, ∑ f ∈ L, boundaryTerm P k g f y) := by
  have hi (f) (hf : f ∈ L) := boundary_integrable hc hg (hL f hf) k
  rw [integral_finsetSum L hi]
  apply RatVal.sum
  intro f hf
  unfold boundaryTerm
  rw [integral_indicator (graph_compact hc (hL _ hf)).measurableSet]
  exact ih _ (graph_region hp (hL _ hf)) (graph_compact hc (hL _ hf)) _ (boundary_poly hg (hL _ hf) k)

theorem moment_step (ih : RationalMoments (Fin n)) (hp : Region P) (hc : IsCompact P)
    {g : Form (Fin n)} (hg : Poly g) (k : ℕ) :
    RatVal (∫ y, ∫ t in slice P y, t^k * g y) := by
  obtain ⟨L,R,he⟩ := endpoints hp hc
  have eq : (fun y => ∫ t in slice P y, t^k * g y) =ᵐ[volume]
      (fun y => (∑ f ∈ R, boundaryTerm P k g f y) - ∑ f ∈ L, boundaryTerm P k g f y) := by
    filter_upwards [ae_distinct L he.affL,ae_distinct R he.affR] with y hL hR
    exact fiber_moment he k g hL hR
  rw [integral_congr_ae eq,integral_sub
    (integrable_finsetSum R fun f hf => boundary_integrable hc hg (he.affR f hf) k)
    (integrable_finsetSum L fun f hf => boundary_integrable hc hg (he.affL f hf) k)]
  exact (sum_rational ih hp hc hg k he.affR).sub (sum_rational ih hp hc hg k he.affL)

end Exact
end
end BasisSampling.Geometry
