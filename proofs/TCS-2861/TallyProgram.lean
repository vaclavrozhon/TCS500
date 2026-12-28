import TallyStorage

/-! A complete pass of the integer matrix recurrence uses the old
table for all updates. The bound established for every partial table
allows a counted loop on the given machine. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Rates
variable (r : Rates s L x)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include r h hx hs

lemma normalizer :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).normalizer) :=
  ((Natural.const _ hx 2).times (r.common h hx hs) hx).power (h.walkCount hx) hx

lemma nextTally (t : Computes (fun i => (s i).oracle) L x (fun i => (s i).tallyWord (f i)))
    (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).tally (f i+1) (a i)) := by
  have B := r.common h hx hs
  have u := h.tallyGet hx hs t a ha
  have v : Natural (fun i => (s i).oracle) L x
      (fun i => ∑ j : (s i).Perm, (s i).transition.w j (a i) * (s i).tally (f i) j) := by
    apply h.orderSum hx hs
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have z := e.tallyGet (f:=fun i => f (p i)) hw (hs.reindex p) (hi.seq (t.reindex p)) j hc
    have q := Rates.numerator (s:=fun i => s (p i)) (r.pull p hi) hw
      ((B.reindex p).after hi) j (fun i => a (p i)) hc (ha.pull p hi)
    exact q.times z hw
  exact (B.times u hx).add v hx

theorem tallyRun : Computes (fun i => (s i).oracle) L x
    (fun i => (s i).tallyWord (s i).rounds) := by
  apply (h.walkCount hx).forNat hx (fun i j => (s i).tallyWord j)
  · exact h.tallyStart hx hs
  · intro κ p j hj
    exact tallySize (hs.reindex p) ((r.normalizer h hx hs).small.reindex p) hj
  · intro κ p j hj w hw hi hc ht
    have e := hi.seq (h.reindex p)
    apply Table.make (a:=fun i k => bin ((s (p i)).tally (j i+1) ((s (p i)).atIndex k)))
      hw (e.numberOfSlots hw (hs.reindex p))
    intro μ q k z hz hu hk
    have hi' := hu.seq (hi.reindex q)
    have e' := hu.seq (e.reindex q)
    have t := e'.decodeIndex hz k hk
    exact Rates.nextTally (s:=fun i => s (p (q i))) (f:=fun i => j (q i))
      (r.pull (p ∘ q) hi') e' hz (hs.reindex (p ∘ q)) (hu.seq (ht.reindex q))
      (fun i => (s (p (q i))).atIndex (k i)) t.contents

end Rates
end
end BasisSampling.Program.Tape
