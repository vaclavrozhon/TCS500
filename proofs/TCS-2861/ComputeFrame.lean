import SelectPivot

/-! A bounded coordinate search. The number of iterations is an
input-length bound. At each successful step the absolute determinant
more than doubles. The last unsuccessful test certifies stability. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def search (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r) :
    ℕ → Choice I p r → Choice I p r
  | 0, c => c
  | k+1, c =>
    match pivot hm ho τ c with
    | none => c
    | some d => search hm ho τ k d

lemma search_correct (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) {τ : Admissible I p r}
    {k l : ℕ} {c : Choice I p r} (hc : Updates τ l c) (hk : 3*N p^2 < l+k) :
    ∃ j, Updates τ j (search hm ho τ k c) ∧ Stable τ (frame τ (search hm ho τ k c)) := by
  induction k generalizing l c with
  | zero =>
    have := (pivot_count hm hp hr hc).1
    omega
  | succ k ih =>
    rw [search]
    cases he : pivot hm ho τ c with
    | none => exact ⟨l,hc,pivot_done hn hm ho hp hr he⟩
    | some d => exact ih (.next hc (pivot_good hm ho hp hr he)) (by omega)

def condition (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r) :=
  search hm ho τ (3*N p^2+1) (Polar.initial τ)

theorem conditioned (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) (τ : Admissible I p r) :
    let c := condition hm ho τ
    (frame τ c).det ≠ 0 ∧ Stable τ (frame τ c) ∧
      simplex I p r ⊆ rounded τ (frame τ c) ∧
      ∀ x ∈ rounded τ (frame τ c), ∀ i, |x i| ≤ 2 := by
  obtain ⟨k,hk,h⟩ := search_correct hn hm ho hp hr (τ:=τ) (k:=3*N p^2+1)
    Updates.start (by omega)
  have he := (pivot_count hm hp hr hk).2
  exact ⟨he,h,Polar.inner hm hp hr τ _,fun _ hx => Polar.outer hm hp hr τ he h hx⟩

end
end BasisSampling.Program.Minimize
