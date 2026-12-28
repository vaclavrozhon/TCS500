import RepeatedPlan

/-! A specification of each direction using only inequalities
on the proposed point. These pointwise conditions suffice for
the entire probability law. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan BitsDraw Rare

def side (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (s : Bool) :=
  if s then center (Axis I p r) (N p) else -center (Axis I p r) (N p)

abbrev twin (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2*d) :=
  finSumFinEquiv.trans (finCongr (two_mul d).symm)

structure Rule (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r ≃ Fin d) where
  tree : Admissible I p r → Bool → Plan (2*d) (Admissible I p r)
  depth : ∀ i s, (tree i s).depth ≤ comparisonsNeeded n d
  select : ∀ i s x, Spacings.Select (tiles τ (frame τ c)) i
    (proposal τ i c e (twin d) (side I p r s) (radius (N p)) x) ((tree i s).answer x)

theorem rules_exist (hm : matroid I) (hp : Promised I p)
    (τ : Admissible I p r) (c : Choice I p r) (e : Axis I p r ≃ Fin d) :
    Nonempty (Rule τ c e) := by
  have hq : RatVal (radius (N p)) := ⟨_,width_eq (N p)⟩
  have h2 : RatVal 2 := ⟨2,by norm_num⟩
  have hb (s : Bool) (j) : RatVal (side I p r s j) := by
    cases s
    · exact (h2.mul hq).neg
    · exact h2.mul hq
  have h (i : Admissible I p r) (s : Bool) := proposal_plan hm hp τ i c e (twin d) (hb s) hq
  unfold Solves at h
  choose t ht hu using h
  exact ⟨t,ht,fun i s x => hu i s x trivial⟩

namespace Rule
variable {τ : Admissible I p r} {c : Choice I p r} {e : Axis I p r ≃ Fin d}
    (R : Rule τ c e)

def advance (i : Admissible I p r) :=
  blend (.leaf i) (blend (R.tree i true) (R.tree i false))

lemma depth_advance (i : Admissible I p r) :
    (R.advance i).depth ≤ comparisonsNeeded n d + 2 := by
  simp only [advance,depth_blend,Plan.depth,zero_max]
  exact Nat.add_le_add_right (Nat.add_le_add_right (max_le (R.depth i true) (R.depth i false)) _) _

lemma to_target (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (i : Admissible I p r) (s : Bool) (j : Admissible I p r)
    (hij : i ≠ j) :
    (R.tree i s).chance j =
      transfer (tiles τ (frame τ c) i) (tiles τ (frame τ c) j)
        (side I p r s) (radius (N p)) /
          (vol (tiles τ (frame τ c) i)*cubeVol (Axis I p r) (radius (N p))) := by
  have hk := (tiling hm hp hr τ hn).toTiles
  have hz : 1 ≤ (N p : ℝ) := by
    have h : 1 ≤ N p := by unfold N; omega
    exact_mod_cast h
  have h : Spacings.KernelTrial (tiles τ (frame τ c)) i (side I p r s) (radius (N p))
      (proposal τ i c e (twin d) (side I p r s) (radius (N p))) :=
    fun _ hB => Spacings.single_trial (hk.compact i) hB (radius_pos hz)
      (place_uniform hm hp hr τ i hn e) (Spacings.move_uniform e _ (radius_pos hz)) (twin d)
  rw [Plan.chance_measure]
  exact Spacings.label_probability hk h (R.select i s) hij

lemma advance_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) (i j : Admissible I p r) :
    (R.advance i).chance j = lazyRow (stationary I p r) (kernel τ c) i j := by
  refine hold (flow hm hp hr τ c hn hs) _ i ?_ j
  intro l hil
  have ht := tiling hm hp hr τ hn
  have he := transfer_reverse (ht.compact l) (ht.compact i)
    (center (Axis I p r) (N p)) (radius (N p))
  rw [chance_blend,R.to_target hm hp hr hn i true l hil,R.to_target hm hp hr hn i false l hil]
  simp only [side,if_true,Bool.false_eq_true,if_false]
  rw [←he,ht.weights]
  unfold kernel cubeFlow completed
  rw [if_neg hil,add_zero,←add_div]
  unfold Geometry.joint
  rw [div_div,div_div]
  congr 1
  ring

end Rule
end Polar
end
end BasisSampling.Program
