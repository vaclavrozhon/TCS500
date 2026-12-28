import OrderSums

/-! Generating the integer weights of the target distribution.
Omitting one factor is a division with a positive divisor. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Instance.zprod_eq (s : Instance) (a : s.Perm) :
    zprod a = ∏ j : Fin s.dim, scaled s.I s.p (pre a.val (s.layout.symm j).val) := by
  let f := fun j : s.AxisIndex => scaled s.I s.p (pre a.val j.val)
  change zprod a = ∏ j, f (s.layout.symm j)
  rw [Equiv.prod_comp s.layout.symm f]
  exact (prod_attach s.active (fun k => scaled s.I s.p (pre a.val k))).symm

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h hx

lemma scaledSlack {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Natural (fun i => (s i).oracle) L x (fun i => scaled (s i).I (s i).p (S i)) := by
  apply ((h.slack hx hs).pos hx).congr
  intro i
  have he : (slackZ (independence (s i).I) (s i).p (S i):ℝ) =
      (scaled (s i).I (s i).p (S i):ℝ) := by
    rw [slackZ_eq (s i).hm (independence_ok (s i).I),scaled_exact (s i).hm (s i).hp]
  have hi : slackZ (independence (s i).I) (s i).p (S i) =
      (scaled (s i).I (s i).p (S i):ℤ) := by exact_mod_cast he
  exact (congrArg Int.toNat hi).trans (Int.toNat_natCast _)

lemma denominatorProduct (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => zprod (a i)) := by
  let v := fun i j => scaled (s i).I (s i).p (pre (a i).val ((s i).layout.symm j).val)
  have he : Natural (fun i => (s i).oracle) L x (fun i => ∏ j, v i j) := by
    refine (Natural.aggregate hx (h.dimensionOf hx) v ?_).2
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have hs := Positions.prefixMask (σ:=fun i => (a (p i)).val)
      (ha.pull p hi) hw (e.dim hw) (e.axisLength hw j hc)
    exact e.scaledSlack hw hs
  exact he.congr (fun i => ((s i).zprod_eq (a i)).symm)

lemma omitFactor (hs : Short L (fun i => (s i).allowance))
    (a : ∀ i, (s i).Perm) (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => exceptOne zprod (a i)) := by
  have hu : Natural (fun i => (s i).oracle) L x (fun i => ∏ j : (s i).Perm, zprod j) := by
    apply h.orderProduct hx hs (fun _ => zprod)
    intro κ p j w hw hi hc
    exact (hi.seq (h.reindex p)).denominatorProduct hw j hc
  apply (hu.div (h.denominatorProduct hx a ha) hx).congr
  intro i
  rw [←omit_prod zprod (a i),Nat.mul_div_cancel_left _ (zprod_pos (s i).hm (s i).hp (s i).chain _)]

lemma totalTarget (hs : Short L (fun i => (s i).allowance)) :
    Natural (fun i => (s i).oracle) L x (fun i => targetMass (s i).I (s i).p (s i).order) := by
  apply h.orderSum hx hs (fun _ => exceptOne zprod)
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).omitFactor hw (hs.reindex p) j hc

end Computes
end
end BasisSampling.Program.Tape
