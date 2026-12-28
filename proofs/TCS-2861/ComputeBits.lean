import SplitBits

/-! The depth of the integration and the number of unexpanded factors
sum to at most N. This invariant keeps the expansion at every level
within a factor 2^N. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

def boundaryBudget (M N c : ℕ) := (M+1)*(c+(N+1)+1)
def bitBudget (M N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => N*b
  | n+1,b =>
    let t := boundaryBudget M N (bitBudget M N n (4*b+2))
    2^N * (t + t + 1 + b + 1)

def SizeBound (M N n : ℕ) :=
  ∀ (b : ℕ) (p : RegionData n) (a : Factors n), p.card ≤ M → n+a.length ≤ N →
    RowsAt b p → FactorsAt b a → Fits (bitBudget M N n b) (compute n p a)

variable {M N b : ℕ} {p : RegionData (n+1)}

lemma height_bits (ih : SizeBound M N n) (hm : p.card ≤ M) (hp : RowsAt b p)
    (k : ℕ) (z : Factors n) (hk : k+z.length ≤ N-(n+1)) (hn : n+1 ≤ N)
    (hz : FactorsAt b z) (s : RegionData n) (hs : s.card ≤ p.card+1)
    (hu : RowsAt (2*b+1) s) :
    Fits (boundaryBudget M N (bitBudget M N n (4*b+2)))
      (∑ u ∈ s, atHeight (compute n) p k z u) := by
  let c := bitBudget M N n (4*b+2)
  have he (u) (h : u ∈ s) : Fits (c+(N+1)) (atHeight (compute n) p k z u) := by
    have hh := hu u h
    have ht := ih (4*b+2) (face p u) (List.replicate (k+1) u ++ z)
      (Finset.card_image_le.trans hm) (by rw [List.length_append,List.length_replicate]; omega)
      (hp.face hh) (hz.next hh _)
    have hq : Fits (N+1) ((k:ℚ)+1) := by
      have hh := Fits.nat (k+1)
      rw [Nat.cast_add,Nat.cast_one] at hh
      exact hh.mono (by omega)
    exact ht.div hq
  exact (Fits.sum _ _ he).mono (Nat.mul_le_mul_right _ (by omega))

theorem compute_bits (M N n : ℕ) : SizeBound M N n := by
  induction n with
  | zero =>
    intro b p a _ ha _ hz
    rw [bitBudget,compute]
    split
    · exact (constant_bits hz).mono (Nat.mul_le_mul_right _ (by omega))
    · exact Fits.zero _
  | succ n ih =>
    intro b p a hm ha hp hz
    let t := boundaryBudget M N (bitBudget M N n (4*b+2))
    have hh (k : ℕ) (z : Factors n) (hk : k+z.length ≤ N-(n+1)) (hw : FactorsAt b z) :
        Fits (t+t+1) (heights (compute n) p k z) :=
      (height_bits ih hm hp k z hk (by omega) hw _ (upper_count p) hp.upper).sub
        (height_bits ih hm hp k z hk (by omega) hw _ (lower_count p) hp.lower)
    rw [compute,bitBudget]
    have he := split_bits hh hz 0 [] (by simp; omega) (by simp [FactorsAt])
    exact he.mono ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))))

end Compute
end BasisSampling.Geometry.Exact
