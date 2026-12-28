import IntegralDigits
import EndpointProgram

/-! A flag selects the leading coordinate in a factor. We count the
flags by a rational sum and multiply only the selected coefficients. -/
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
variable {m n k b : ι → ℕ}

namespace Natural
variable (hz : Natural O L x f) (hm : Unary O L x m) (hk : Unary O L x k) (hx : Sized L x)
include hz hm hk hx

lemma nSelected :
    Fraction O L x (fun i => (selected (flags (m i) (k i) (f i)) : ℚ)) := by
  let t := fun i => flags (m i) (k i) (f i)
  refine Fraction.congr (Fraction.sum hx hk
    (fun i j => if t i j = 0 then (1:ℚ) else 0) ?_) ?_
  · intro κ p j w hw hi hc
    have u := ((hz.reindex p).after hi).useFlag (hi.seq (hm.reindex p))
      (hi.seq (hk.reindex p)) hw j hc
    apply (u.pickRat hw (.constant _ hw 1) (.constant _ hw 0)).congr
    intro i; simp [t]
  · intro i
    simp [selected,t]

variable {a : ∀ i, ArrayOf (n i+1) (k i)} (h : Deck O L x a)
include h

lemma leadingCoeff :
    Fraction O L x (fun i => leading (a i) (flags (m i) (k i) (f i))) := by
  unfold leading
  apply Fraction.prod hx hk
  intro κ p j w hw hi hc
  have v := ((h.pull p hi).get hw j hc).top hw
  have u := ((hz.reindex p).after hi).useFlag (hi.seq (hm.reindex p))
    (hi.seq (hk.reindex p)) hw j hc
  apply (u.pickRat hw v (.constant _ hw 1)).congr
  intro i; simp

lemma ratio :
    Fraction O L x (fun i => factorRate (a i) (flags (m i) (k i) (f i))) :=
  (hz.leadingCoeff hm hk hx h).div ((hz.nSelected hm hk hx).add (.constant _ hx 1) hx) hx

lemma newFactors (hn : Unary O L x n) {u : ∀ i, Row (n i)} (v : Form O L x u) :
    Deck O L x (fun i => nextFactors (a i) (flags (m i) (k i) (f i)) (u i)) := by
  unfold nextFactors
  refine Deck.cons ?_ v hx hn
  apply Deck.make hx hn hk
  intro κ p j w hw hi hc
  have g := ((hz.reindex p).after hi).useFlag (hi.seq (hm.reindex p))
    (hi.seq (hk.reindex p)) hw j hc
  have r := (h.pull p hi).get hw j hc
  apply (Form.choose g hw (v.pull p hi) r.drop).congr
  intro i; simp [Compute.remaining]

end Natural
end
end BasisSampling.Program.Tape
