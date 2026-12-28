import RationalInverse

/-! Locating the target order requires only the order of its
scores within each block. One further test checks the cost. -/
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

def entry (σ : Order n) (k : ℕ) : Option (Fin n) :=
  if h : k < n then some (σ.symm ⟨k,h⟩) else none
def extended (y : Score n) : Option (Fin n) → ℝ
  | none => 0
  | some i => y i

lemma position (σ : Order n) (y : Score n) (k : ℕ) :
    pos σ y k = extended y (entry σ k) := by
  unfold pos entry
  split <;> rfl

lemma preserve_cone (σ : Admissible I p r) {x y : Score n}
    (h : ∀ i j, extended x i ≤ extended x j ↔ extended y i ≤ extended y j)
    (hx : ∀ j, 0 ≤ gaps σ x j) : ∀ j, 0 ≤ gaps σ y j := by
  intro j
  have hh := hx j
  simp only [gaps,diff,sub_nonneg,position] at hh ⊢
  exact (h _ _).mp hh

lemma score_aff (τ : Admissible I p r) (v : Vec m → Vector I p r)
    (hv : ∀ i, Aff (fun x => v x i)) (i : Option (Fin n)) :
    Aff (fun x => extended (score τ (v x)) i) := by
  cases i with
  | none => exact .const .zero
  | some i =>
    change Aff (fun x => ∑ j : Axis I p r, if i ∈ pre τ.val j.val then v x j else 0)
    refine Aff.sum (univ : Finset (Axis I p r)) (fun j (x : Vec m) => if i ∈ pre τ.val j.val then v x j else 0) ?_
    intro j _
    by_cases h : i ∈ pre τ.val j.val
    · simp only [if_pos h]
      exact hv _
    · simp only [if_neg h]
      exact .const .zero

lemma cost_aff (σ τ : Admissible I p r) (v : Vec m → Vector I p r)
    (hv : ∀ i, Aff (fun x => v x i)) :
    Aff (fun x => 1 - cost σ ((transform σ τ).mulVec (v x))) := by
  apply (Aff.const .one).sub
  exact Aff.sum univ (fun j x => slack I p (pre σ.val j.val) *
      (transform σ τ).mulVec (v x) j)
    fun j _ => .mul (slack_rat _ _ _) (Spacings.apply_mat _ (trans_rat σ τ) v hv _)

lemma choose_tile (hm : matroid I) (hp : Promised I p)
    (τ i : Admissible I p r) (c : Choice I p r) (v : Vec m → Vector I p r)
    (hv : ∀ j, Aff (fun x => v x j)) :
    Solves (1+(n+1)*(n+1)) Set.univ
      (fun x => Spacings.Select (tiles τ (frame τ c)) i (v x)) := by
  let w := fun x => (frame τ c).mulVec (v x)
  have hw : ∀ j, Aff (fun x => w x j) :=
    Spacings.apply_mat _ (frame_rat τ c) v hv
  rw [show n+1 = Fintype.card (Option (Fin n)) by simp]
  apply comparisons (fun j x => extended (score τ (w x)) j) (score_aff τ w hw) i
  intro x
  obtain ⟨σ,hσ⟩ := sort_exists hm hp r (score τ (w x))
  apply split_test (k:=0) (cost_aff σ τ w hw)
  · refine ⟨.leaf σ,le_rfl,fun y hy => ?_⟩
    have hc : w y ∈ cell σ τ := by
      rw [membership hm hp]
      refine ⟨?_,sub_nonneg.mp hy.2⟩
      rw [coordinates hm hp]
      exact preserve_cone σ hy.1 hσ
    exact ⟨fun _ => hc,fun _ _ => hc⟩
  · refine ⟨.leaf i,le_rfl,fun y hy => ?_⟩
    refine ⟨fun hn => (hn rfl).elim,fun j hj => ?_⟩
    have hc : w y ∈ cell σ τ := by
      refine ⟨(show w y ∈ cell j τ from hj).1,?_⟩
      rw [coordinates hm hp]
      exact preserve_cone σ hy.1 hσ
    exact (hy.2 (sub_nonneg.mpr (((membership hm hp σ τ _).mp hc).2))).elim

end Polar
end
end BasisSampling.Program
