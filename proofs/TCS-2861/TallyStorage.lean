import TransitionCounts

/-! Exact walk counts are stored at the addresses used to enumerate
the orders. The bound on a whole row follows from the total mass
of the walk, including the first and the final iteration. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Instance
variable (s : Instance)
def tally (t : ℕ) := walkCounts s.transition.B s.transition.w seed t
def tallyWord (t : ℕ) := tab (fun j => bin (s.tally t (s.atIndex j)))
def rounds := stepsNeeded s.p (precise s.input)
def normalizer := (2*s.transition.B)^s.rounds

lemma tallyBound (t : ℕ) (ht : t ≤ s.rounds) (a : s.Perm) :
    s.tally t a ≤ s.normalizer := by
  have v : records seed 1 (BitsDraw.initial (I:=s.I) (p:=s.p) (r:=s.order)) := by
    intro i; simp [BitsDraw.initial]
  have z := walk_counts s.transition.counts v t
  have hh := records_le z (Walk.iter_law s.transition.flow (init_law s.I s.p s.order) t) a
  rw [one_mul] at hh
  exact hh.trans (Nat.pow_le_pow_right (by have := s.transition.positive; positivity) ht)
end Instance

lemma tallySize (hs : Short L (fun i => (s i).allowance))
    (hn : Small L (fun i => (s i).normalizer)) (hf : ∀ i, f i ≤ (s i).rounds) :
    Sized L (fun i => (s i).tallyWord (f i)) := by
  apply tab_size (b:=fun i j => bin ((s i).tally (f i) ((s i).atIndex j)))
    (hs.below (fun i => (s i).slotsBound))
  intro κ p j
  exact ((hn.reindex p).below (fun i => (s (p i)).tallyBound _ (hf _) _)).sized

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include h hx hs

lemma tallyGet (t : Computes (fun i => (s i).oracle) L x (fun i => (s i).tallyWord (f i)))
    (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).tally (f i) (a i)) := by
  apply (Table.read (a:=fun i j => bin ((s i).tally (f i) ((s i).atIndex j)))
    t hx (fun i => number (a i)) (h.address hx hs a ha)).congr
  intro i
  rw [Instance.atNumber]

lemma tallyStart :
    Computes (fun i => (s i).oracle) L x (fun i => (s i).tallyWord 0) := by
  apply Table.make (a:=fun i j => bin ((s i).tally 0 ((s i).atIndex j))) hx
    (h.numberOfSlots hx hs)
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have f := e.decodeIndex hw j hc
  have eq := Positions.same hw (e.dim hw) (fun i => (s (p i)).atIndex (j i))
    (fun i => (s (p i)).base) f.contents (e.orderPositions hw)
  apply Computes.congr (eq.pickNat hw (Natural.const _ hw 1) (Natural.const _ hw 0))
  intro i
  by_cases hu : (s (p i)).atIndex (j i) = (s (p i)).base <;>
    (unfold Instance.base at hu; simp [Instance.tally,walkCounts,BitsDraw.seed,Instance.base,hu])
end Computes
end
end BasisSampling.Program.Tape
