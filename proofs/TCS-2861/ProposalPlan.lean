import LocateTile

/-! Freezing the comparisons in the first half of the random
coordinates makes the proposed endpoint affine in all coordinates.
It can then be classified by the score comparisons. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary.Plan
variable {m : ℕ}

def proposal (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (b : Vector I p r) (r₀ : ℝ) :=
  Spacings.destination (place τ (frame τ c) i e) (Spacings.move e b r₀) ∘ Spacings.split a

def proposalAt (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) (b : Vector I p r) (r₀ : ℝ)
    (u : Vec d) (x : Vec m) :=
  let z := Spacings.split a x
  let v := Spacings.gaps (z.1 ∘ Tuple.sort u) ∘ e
  (frame τ c)⁻¹.mulVec ((cellMap i τ).mulVec v) + Spacings.move e b r₀ z.2

lemma cell_mat_rat (i τ : Admissible I p r) (k l : Axis I p r) :
    RatVal (cellMap i τ k l) := by
  rw [cellMap,Matrix.mul_diagonal,length]
  exact (trans_rat _ _ _ _).mul (slack_rat _ _ _).inv

lemma proposal_fixed (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    {b : Vector I p r} {r₀ : ℝ} (hb : ∀ j, RatVal (b j)) (hr : RatVal r₀)
    (u : Vec d) (j : Axis I p r) :
    Aff (fun x => proposalAt τ i c e a b r₀ u x j) := by
  let w (x : Vec m) := (Spacings.split a x).1 ∘ Tuple.sort u
  have hw (l : Fin d) : Aff (fun x => w x l) := .proj (a (.inl (Tuple.sort u l)))
  let v (x : Vec m) := Spacings.gaps (w x) ∘ e
  have hv (l : Axis I p r) : Aff (fun x => v x l) :=
    Spacings.apply_mat _ (Spacings.inverse_rat _ (Spacings.sum_rat d)) w hw (e l)
  have hc := Spacings.apply_mat _ (cell_mat_rat i τ) v hv
  have ht := Spacings.apply_mat _ (Spacings.inverse_rat _ (frame_rat τ c))
    (fun x => (cellMap i τ).mulVec (v x)) hc j
  have h2 : RatVal 2 := ⟨2,by norm_num⟩
  exact ht.add ((Aff.mul (h2.mul hr) (.proj (a (.inr (e j))))).add
    (.const ((hb j).sub hr)))

def comparisonsNeeded (n d : ℕ) := 1+(n+1)*(n+1)+d*d

theorem proposal_plan (hm : matroid I) (hp : Promised I p)
    (τ i : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m)
    {b : Vector I p r} {r₀ : ℝ} (hb : ∀ j, RatVal (b j)) (hr : RatVal r₀) :
    Solves (comparisonsNeeded n d) Set.univ (fun x =>
      Spacings.Select (tiles τ (frame τ c)) i (proposal τ i c e a b r₀ x)) := by
  let v (j : Fin d) (x : Vec m) := (Spacings.split a x).1 j
  have hv (j : Fin d) : Aff (v j) := .proj (a (.inl j))
  unfold comparisonsNeeded
  have he : 1 + (n+1)*(n+1) + d*d =
      1 + (n+1)*(n+1) + Fintype.card (Fin d)*Fintype.card (Fin d) := by simp
  rw [he]
  apply comparisons v hv i
  intro x
  let u := (Spacings.split a x).1
  obtain ⟨t,ht,hu⟩ := choose_tile hm hp τ i c _ (proposal_fixed τ i c e a hb hr u)
  refine ⟨t,ht,fun y hy => ?_⟩
  have h : proposal τ i c e a b r₀ y = proposalAt τ i c e a b r₀ u y := by
    have hs := Spacings.fixed_order u (Spacings.split a y).1 hy
    simp only [proposal,Function.comp_apply,Spacings.destination,place,scatter,
      Spacings.sample,hs,proposalAt]
  dsimp only
  rw [h]
  exact hu y trivial

end Polar
end
end BasisSampling.Program
