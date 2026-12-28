import PairInputs

/-! Computing a non-lazy transition uses the volume of its starting
tile. The total volume and the normalization of the stationary law
cancel. The algorithm works directly with the supplied arrays of rows. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

def cubeQ (m k : ℕ) := (2*width m)^k

def matrixEntry (m : ℕ) (T : α → RegionData n) (U : α → α → RegionData d) (i j : α) : ℚ :=
  let w := fun k => volumeOf (U i k) + volumeOf (U k i)
  let Z := 2 * volumeOf (T i) * cubeQ m n
  w j / Z + if i = j then 1 - (∑ k, w k)/Z else 0

def matrixDen (f : α → α → ℚ) := ∏ z : α × α, (f z.1 z.2).den
def matrixNum (f : α → α → ℚ) (i j : α) := (f i j).num.toNat * (matrixDen f / (f i j).den)

lemma cubeQ_eq (m : ℕ) {ι : Type} [Fintype ι] (e : ι ≃ Fin n) :
    (cubeQ m n:ℝ) = cubeVol ι (radius m) := by
  simp [cubeQ,cubeVol,width_eq,(Fintype.card_congr e).trans (Fintype.card_fin n)]

lemma cancel_volume (x w v u t : ℝ) (hu : 0 < u) (b : Prop) [Decidable b] :
    x / (2 * (u*v) * t) + (if b then 1 - w / (2 * (u*v)*t) else 0) =
    (x / (2 * v * t) + (if b then u - w / (2*v*t) else 0)) / u := by
  rw [add_div]
  split
  · rw [sub_div,div_self hu.ne']
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [zero_div]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

end Compute
end BasisSampling.Geometry.Exact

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

def entries := matrixEntry (N p) (tileData τ c e) (pairData τ c f)

theorem entries_exact (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) (i j : Admissible I p r) :
    (entries τ c e f i j:ℝ) = kernel τ c i j / stationary I p r i := by
  let K := tiles τ (frame τ c)
  let H := rounded τ (frame τ c)
  let M := joint K (center _ (N p)) (radius (N p))
  let v := cubeVol (Axis I p r) (radius (N p))
  let μ := stationary I p r
  have hh : (volumeOf (tileData τ c e i):ℝ) = μ i * vol H :=
    (tileQ_eq τ c e i hm hp hr hn hs).trans ((tiling hm hp hr τ hn).weights i)
  have he (k : Admissible I p r) :
      ((volumeOf (pairData τ c f i k) + volumeOf (pairData τ c f k i):ℚ):ℝ) = M i k := by
    rw [Rat.cast_add]
    exact congrArg₂ (· + ·) (pairQ_eq τ c f i k hm hp hr hn hs)
      (pairQ_eq τ c f k i hm hp hr hn hs)
  have hu : 0 < μ i := (flow hm hp hr τ c hn hs).pos i
  change _ = completed μ M (2*vol H*v) i j / μ i
  rw [completed]
  unfold entries matrixEntry
  dsimp only
  rw [Rat.cast_add,Rat.cast_div,apply_ite Rat.cast,Rat.cast_sub,Rat.cast_div,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one,
    hh,cubeQ_eq _ e]
  simp_rw [he]
  have hc := cancel_volume (M i j) (∑ k, M i k) (vol H) (μ i) v hu (i=j)
  by_cases h : i = j <;> simpa only [h,if_pos,if_neg] using hc

theorem entries_canonical (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c)) (i j : Admissible I p r) :
    entries τ c e f i j = fractions hm hp hr τ c hn (i,j) := by
  have h := (entries_exact τ c e f hm hp hr hn hs i j).trans
    (fraction_entry hm hp hr τ c hn i j).symm
  exact_mod_cast h

end Polar
end
end BasisSampling.Program
