import LazyRow
import CubeInputs

/-! A one-step tree on two d-dimensional independent points and
two further uniform coordinates. Its outcome agrees exactly with
the lazy transition used in the convergence estimate. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {m : ℕ}

theorem one_step (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ i : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c))
    (e : Axis I p r ≃ Fin d) (a : Fin d ⊕ Fin d ≃ Fin m) :
    ∃ t : Plan (m+2) (Admissible I p r), t.depth ≤ comparisonsNeeded n d + 2 ∧
      ∀ j, t.chance j = lazyRow (stationary I p r) (kernel τ c) i j := by
  let b := center (Axis I p r) (N p)
  let r₀ := radius (N p)
  have hz : 1 ≤ (N p : ℝ) := by
    have h : 1 ≤ N p := by unfold N; omega
    exact_mod_cast h
  have hr₀ : 0 < r₀ := radius_pos hz
  have hq : RatVal r₀ := ⟨_,width_eq (N p)⟩
  have h2 : RatVal 2 := ⟨2,by norm_num⟩
  have hb (j) : RatVal (b j) := h2.mul hq
  have hb' (j) : RatVal ((-b) j) := (hb j).neg
  obtain ⟨u,du,hu⟩ := directed hm hp hr τ i c hn e a hb hq hr₀
  obtain ⟨v,dv,hv⟩ := directed hm hp hr τ i c hn e a hb' hq hr₀
  let w := blend u v
  have hw : w.depth ≤ comparisonsNeeded n d + 1 := by
    rw [show w = blend u v from rfl,depth_blend]
    exact Nat.add_le_add_right (max_le du dv) _
  refine ⟨blend (.leaf i) w,?_,?_⟩
  · rw [depth_blend,depth,zero_max]
    exact Nat.add_le_add_right hw 1
  · apply hold (flow hm hp hr τ c hn hs)
    intro j hij
    let K := tiles τ (frame τ c)
    have ht := tiling hm hp hr τ hn
    have he := transfer_reverse (ht.compact j) (ht.compact i) b r₀
    rw [show w = blend u v from rfl,chance_blend,hu j hij,hv j hij,←he,ht.weights]
    unfold kernel cubeFlow completed
    rw [if_neg hij,add_zero]
    change (transfer (K i) (K j) b r₀ / _ + transfer (K j) (K i) b r₀ / _)/2 = _
    rw [←add_div]
    unfold Geometry.joint
    rw [div_div,div_div]
    congr 1
    ring

end Polar
end
end BasisSampling.Program
