import FrameTrials

/-! The search looks at two signs for each pair of a coordinate and
a possible replacement position. It stops at the first increase by
a factor greater than two. If the list is empty the test is vacuous. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def axes (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : List (Axis I p r) :=
  Finset.univ.sort (· ≤ ·)

def trials (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : List (Trial I p r) :=
  (axes I p r).flatMap fun i =>
    [true,false].flatMap fun b => (axes I p r).map fun j => (i,b,j)

lemma mem_axes (i : Axis I p r) : i ∈ axes I p r := by
  simp [axes]

lemma mem_trials (u : Trial I p r) : u ∈ trials I p r := by
  obtain ⟨i,b,j⟩ := u
  refine List.mem_flatMap.mpr ⟨i,mem_axes _,List.mem_flatMap.mpr ⟨b,?_,
    List.mem_map.mpr ⟨j,mem_axes _,rfl⟩⟩⟩
  cases b <;> simp

lemma trials_length (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    (trials I p r).length = 2 * Fintype.card (Axis I p r)^2 := by
  simp [trials,List.length_flatMap,axes]
  ring

def pivot (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) : Option (Choice I p r) :=
  ((trials I p r).find? fun u => wins O τ c (candidate hm ho τ c u)).map
    (candidate hm ho τ c)

lemma pivot_good (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) {τ : Admissible I p r} {c d : Choice I p r}
    (h : pivot hm ho τ c = some d) : Improves τ c d := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  have hw := List.find?_some hu
  exact (candidate_iff hm ho hp hr τ c u).mp hw

lemma pivot_done (hn : 0 < n) (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) {τ : Admissible I p r} {c : Choice I p r}
    (h : pivot hm ho τ c = none) : Stable τ (frame τ c) := by
  by_contra he
  obtain ⟨u,hu⟩ := candidate_exists hn hm ho hp hr τ c he
  simp only [pivot,Option.map_eq_none_iff,List.find?_eq_none] at h
  exact h u (mem_trials u) hu

end
end BasisSampling.Program.Minimize
