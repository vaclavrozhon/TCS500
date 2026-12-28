import TrialWeights

/-! Computing the normalization factor of the proposal. We use a
unary exponent and an explicit bit bound on all intermediate powers. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute

lemma fraction_power_bound {n : ℕ} {a : ℚ} (h : Fits n a) (k : ℕ) :
    Fits (n*k) (a^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Fits.one _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma Fraction.power {a : ι → ℚ} (u : Fraction O L x a) (h : Unary O L x f) (hx : Sized L x) :
    Fraction O L x (fun i => (a i)^(f i)) := by
  apply Computes.fraction
  apply h.forNat hx (fun i j => ratWord ((a i)^j))
  · apply (Computes.constant O hx (ratWord 1)).congr
    intro i; simp
  · intro κ p j hj
    have hs := (u.word hx).size
    apply rat_short ((hs.mul h.short).reindex p)
    intro i
    exact (fraction_power_bound (rat_length _) (j i)).mono (Nat.mul_le_mul_left _ (hj i))
  · intro κ p j hj w hw hi hc hv
    apply ((hv.fraction.mul (u.pull p hi) hw).word hw).congr
    intro i; rw [pow_succ]

lemma Unary.cube (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Fraction O L x (fun i => cubeQ (f i) (g i)) :=
  ((Fraction.constant O hx 2).mul (h.radius hx) hx).power k hx

namespace Instance
variable (s : Instance)
def pairLayout : s.AxisIndex ⊕ s.AxisIndex ≃ Fin (2*s.dim) :=
  (Equiv.sumCongr s.layout s.layout).trans (twin s.dim)
def tileVol (a : s.Perm) := volumeOf (tileData s.base s.basisFrame s.layout a)
def jointVol (a b : s.Perm) := volumeOf (pairData s.base s.basisFrame s.pairLayout a b)
def bothWays (a b : s.Perm) := s.jointVol a b + s.jointVol b a

lemma rate_eq (a b : s.Perm) :
    let z := 2 * s.tileVol a * cubeQ (N s.p) s.dim
    s.rate a b = s.bothWays a b / z + if a = b then 1 - (∑ j, s.bothWays a j) / z else 0 := by
  exact (entries_canonical s.base s.basisFrame s.layout s.pairLayout s.hm s.hp s.chain
    s.good.1 s.good.2 a b).symm
end Instance
end
end BasisSampling.Program.Tape
