import EntrySize

/-! The integer matrix produced by the finite rational calculation is
exactly the one used by the repair program. Its bit length depends
on the input length and the number of admissible orders. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
variable {l : ℕ} (τ : Admissible I p r) (c : Choice I p r)
    (e : Axis I p r ≃ Fin d) (f : Axis I p r ⊕ Axis I p r ≃ Fin l)
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))

theorem counted_matrix :
    (counted hm hp hr τ c hn hs).B = matrixDen (entries τ c e f) ∧
    (counted hm hp hr τ c hn hs).w = matrixNum (entries τ c e f) := by
  have he : fractions hm hp hr τ c hn =
      fun z => entries τ c e f z.1 z.2 :=
    funext fun z => (entries_canonical τ c e f hm hp hr hn hs z.1 z.2).symm
  simp only [counted,he]
  exact ⟨rfl,rfl⟩

def tileBits (k m : ℕ) := 2^((k+(k+1)+4)*(k+1))*(tileBudget m+1)
def rateBits (k m s : ℕ) := entryBits m k s (tileBits k m) (pairBits k m)
def denomBits (k m s : ℕ) := rateBits k m s*(s*s)

include hm hp in
lemma entries_size (i j : Admissible I p r) :
    Fits (rateBits d (N p) (Fintype.card (Admissible I p r))) (entries τ c e f i j) := by
  have hu (i j) : Fits (pairBits d (N p)) (volumeOf (pairData τ c f i j)) := by
    have hh := pairQ_size τ c f i j hm hp
    rw [(Fintype.card_congr e).trans (Fintype.card_fin d)] at hh
    exact hh
  exact entry_bound _ _ _ (fun i => tileQ_size τ c e i hm hp) hu i j

theorem counted_bound :
    let k := Fintype.card (Axis I p r)
    let s := Fintype.card (Admissible I p r)
    let t := counted hm hp hr τ c hn hs
    t.B ≤ 2^denomBits k (N p) s ∧
      ∀ i j, t.w i j ≤ 2^(rateBits k (N p) s + denomBits k (N p) s) := by
  let e := Fintype.equivFin (Axis I p r)
  let f := Fintype.equivFin (Axis I p r ⊕ Axis I p r)
  have he := entries_size τ c e f hm hp
  obtain ⟨hd,hw⟩ := counted_matrix τ c e f hm hp hr hn hs
  dsimp only
  rw [hd,hw]
  exact ⟨den_bound _ he,num_bound _ he⟩

end Polar
end
end BasisSampling.Program
