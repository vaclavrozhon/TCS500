import BitScale

/-! The two volume calculations contribute only an exponential in
the square of the input parameter to the number of bits. All
polynomial factors here come from explicit row operations. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
namespace Scale
variable {m k : ℕ}

lemma tile (hm : 1 ≤ m) : Scale m 18 (tileBudget m) := by
  have t := self hm
  have h : Scale m 5 (rowBudget m) := ((t.add hm (t.mul (t.add hm one))).add hm one)
  have f : Scale m 8 (firstBudget m) := t.mul ((h.add hm zero).add hm one)
  have g : Scale m 11 (gapBudget m) := t.mul ((zero.add hm f).add hm one)
  exact (g.add hm ((t.mul ((h.add hm g).add hm one)).add hm one)).mono (by decide)

lemma volume_tile (hm : 1 ≤ m) (hk : k ≤ m) : Scale m 34 (tileBits k m) := by
  have hw : (k+(k+1)+4)*(k+1) ≤ 14*m^2 := by
    calc
      _ ≤ (7*m)*(2*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  exact ((expo hw).mul ((tile hm).add hm one)).mono (by decide)

lemma volume_pair (hm : 1 ≤ m) (hk : k ≤ m) : Scale m 60 (pairBits k m) := by
  have hw : (2*k+(4*k+2)+4)*(2*k+1) ≤ 36*m^2 := by
    calc
      _ ≤ (12*m)*(3*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hp := (tile hm).add hm ((small hm 13).add hm ((small hm 2).mul (self hm)))
  exact ((expo hw).mul (hp.add hm one)).mono (by decide)

lemma divisor (hm : 1 ≤ m) (hk : k ≤ m) :
    Scale m 36 (divisorBits m k (tileBits k m)) := by
  have h := (small hm 8).add hm ((small hm 2).mul (self hm))
  exact ((small hm 1).add hm (volume_tile hm hk)).add hm
    (((self hm).weaken hk).mul ((small hm 1).add hm h))

lemma matrix (hm : 1 ≤ m) (hk : k ≤ m) {s : ℕ} (hs : Scale m 1 s) :
    Scale m 104 (rateBits k m s) := by
  have hp := volume_pair hm hk
  have hw := (hp.add hm hp).add hm (small hm 1)
  have hz := divisor hm hk
  have he := (zero.add hm ((hs.mul (hw.add hm (small hm 1))).add hm hz)).add hm (small hm 1)
  exact (((hw.add hm hz).add hm he).add hm (small hm 1)).mono (by decide)
end Scale
end Polar
end
end BasisSampling.Program
