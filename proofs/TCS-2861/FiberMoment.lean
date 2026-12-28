import EndpointLists
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A vertical moment is a sum of contributions at its upper
endpoints minus the corresponding sum at its lower endpoints.
The formula holds almost everywhere in the other coordinates. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

def boundaryTerm (P : Set (Vec (n+1))) (k : ℕ) (g f : Form (Fin n)) (y : Vec n) :=
  (onGraph P f).indicator (fun z => (f z)^(k+1)/((k:ℝ)+1) * g z) y

variable {P : Set (Vec (n+1))} {L R : Finset (Form (Fin n))} {y : Vec n}

lemma boundary_unique (k : ℕ) (g : Form (Fin n)) {f : Form (Fin n)} (hf : f ∈ L)
    (hy : f y ∈ slice P y) (hd : DistinctAt L y)
    (hu : ∀ q ∈ L, q y ∈ slice P y → q y = f y) :
    ∑ q ∈ L, boundaryTerm P k g q y = (f y)^(k+1) / ((k:ℝ)+1) * g y := by
  rw [Finset.sum_eq_single_of_mem f hf]
  · exact indicator_of_mem (show y ∈ onGraph P f from hy) _
  · intro q hq hn
    exact indicator_of_notMem (show y ∉ onGraph P q from
      fun h => hd q hq f hf hn (hu q hq h)) _

theorem fiber_moment (he : Endpoints P L R) (k : ℕ) (g : Form (Fin n))
    (hl : DistinctAt L y) (hr : DistinctAt R y) :
    (∫ t in slice P y, t^k * g y) =
      (∑ q ∈ R, boundaryTerm P k g q y) - ∑ q ∈ L, boundaryTerm P k g q y := by
  by_cases hn : (slice P y).Nonempty
  · obtain ⟨l,hL,hmax⟩ := L.exists_max_image (fun f => f y) he.left
    obtain ⟨u,hR,hmin⟩ := R.exists_min_image (fun f => f y) he.right
    have hh : slice P y = Icc (l y) (u y) := by
      ext t
      rw [he.describes y hn t]
      exact ⟨fun h => ⟨h.1 _ hL,h.2 _ hR⟩,fun h => ⟨fun f hf => (hmax f hf).trans h.1,
        fun f hf => h.2.trans (hmin f hf)⟩⟩
    have h : l y ≤ u y := Set.nonempty_Icc.mp (hh ▸ hn)
    have h₁ := boundary_unique k g hL (P:=P) (y:=y) (by rw [hh]; exact left_mem_Icc.mpr h) hl
      (fun q hq h' => le_antisymm (hmax q hq) (((he.describes y hn _).mp h').1 _ hL))
    have h₂ := boundary_unique k g hR (P:=P) (y:=y) (by rw [hh]; exact right_mem_Icc.mpr h) hr
      (fun q hq h' => le_antisymm (((he.describes y hn _).mp h').2 _ hR) (hmin q hq))
    rw [h₂,h₁,hh,integral_mul_const,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h,
      integral_pow]
    ring
  · have hz (q : Form (Fin n)) : boundaryTerm P k g q y = 0 :=
      indicator_of_notMem (show y ∉ onGraph P q from fun h => hn ⟨q y,h⟩) _
    simp [Set.not_nonempty_iff_eq_empty.mp hn,hz]

end Exact
end
end BasisSampling.Geometry
