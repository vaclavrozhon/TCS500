import MatrixFormula
import RepairReduction

/-! The two geometric inputs to the transition matrix. The sum of
outward moves accounts for the holding probability on the diagonal. -/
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

def TileAlgorithm := ∀ {ι : Type} {s : ι → Instance} {L : ι → ℕ} {x : ι → Bits},
    Computes (fun i => (s i).oracle) L x (fun i => (s i).input) → Sized L x →
    Short L (fun i => (s i).allowance) → ∀ a : ∀ i, (s i).Perm,
    Positions (fun i => (s i).oracle) L x (fun i => (a i).val) →
    Fraction (fun i => (s i).oracle) L x (fun i => (s i).tileVol (a i))

def JointAlgorithm := ∀ {ι : Type} {s : ι → Instance} {L : ι → ℕ} {x : ι → Bits},
    Computes (fun i => (s i).oracle) L x (fun i => (s i).input) → Sized L x →
    Short L (fun i => (s i).allowance) → ∀ a b : ∀ i, (s i).Perm,
    Positions (fun i => (s i).oracle) L x (fun i => (a i).val) →
    Positions (fun i => (s i).oracle) L x (fun i => (b i).val) →
    Fraction (fun i => (s i).oracle) L x (fun i => (s i).jointVol (a i) (b i))

theorem rates_from_volumes (t : TileAlgorithm) (u : JointAlgorithm)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (_hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance)) : Rates s L x := by
  intro κ p a b w hw hi ha hb
  have he := hi.seq (h.reindex p)
  have vs := hs.reindex p
  have v := t he hw vs a ha
  have k := (he.budgetN hw).cube (he.dimensionOf hw) hw
  have z := ((Fraction.constant _ hw 2).mul v hw).mul k hw
  have y := (u he hw vs a b ha hb).add (u he hw vs b a hb ha) hw
  have sum : Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => ∑ j, (s (p i)).bothWays (a i) j) := by
    apply he.orderRat hw vs
    intro μ q c r hr hv hc
    have H := hv.seq (he.reindex q)
    have d : Positions (fun i => (s (p (q i))).oracle) (fun i => L (p (q i))) r
        (fun i => (a (q i)).val) := ha.pull q hv
    have K := vs.reindex q
    exact (u H hr K (fun i => a (q i)) c d hc).add (u H hr K c (fun i => a (q i)) hc d) hr
  have e := Positions.same hw (he.dim hw) a b ha hb
  have diff := (Fraction.constant _ hw 1).sub (sum.div z hw) hw
  apply ((y.div z hw).add (e.pickRat hw diff (Fraction.constant _ hw 0)) hw).congr
  intro i
  rw [Instance.rate_eq]
  by_cases e : a i = b i <;> simp only [decide_eq_true_eq, if_pos, e, Instance.bothWays]

theorem sufficient_volumes (t : TileAlgorithm) (u : JointAlgorithm) :
    Atlas500.GroupC.TCS2861 :=
  sufficient_rates (rates_from_volumes t u Repair.read.2.1 Repair.input_bound Repair.allowance)
end
end BasisSampling.Program.Tape
