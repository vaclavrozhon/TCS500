import WeightIntervals

/-! Locating the interval of a binary trial code. The running total
and a single order suffice. No array of partial sums is required. -/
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

lemma scanStep (v : Natural (fun i => (s i).oracle) L x f)
    (j : ∀ i, (s i).Index) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
    (ht : Computes (fun i => (s i).oracle) L x (fun i => (s i).scanWord (f i) (j i).val)) :
    Computes (fun i => (s i).oracle) L x (fun i => (s i).scanWord (f i) ((j i).val+1)) := by
  let a := fun i => (s i).atIndex (j i)
  have he := h.decodeIndex hx j hj
  have t := r.weight h hx hs a he.contents
  have w := he.success.pickNat hx t (Natural.const _ hx 0)
  have old : Natural (fun i => (s i).oracle) L x (fun i => (s i).total (j i).val) := ht.left
  have u := old.add w hx
  have flag := (v.less old hx).two (v.less u hx) hx (fun l h => !l && h)
  have p := Positions.word (σ:=fun i => (a i).val) he.contents hx (h.dim hx)
  apply (Computes.pair u (Computes.choose flag hx p ht.right) hx).congr
  intro i
  rw [Instance.scanWord,Instance.total_succ,Instance.chosen_succ]
  let P := (s i).total (j i).val ≤ f i ∧ f i < (s i).total (j i).val + (s i).increment (j i)
  have e : (!decide (f i < (s i).total (j i).val) &&
      decide (f i < (s i).total (j i).val + (s i).increment (j i))) = true ↔ P := by
    simp [P]
  change frame _ (if (!decide (f i < (s i).total (j i).val) &&
    decide (f i < (s i).total (j i).val + (s i).increment (j i))) = true then _ else _) = _
  rw [if_congr e rfl rfl]
  by_cases z : P
  · rw [if_pos z,if_pos z]; rfl
  · rw [if_neg z,if_neg z]; rfl

theorem select (v : Natural (fun i => (s i).oracle) L x f) :
    Positions (fun i => (s i).oracle) L x (fun i => ((s i).repairTable.select (f i)).val) := by
  have ht := (r.size h hx hs).small
  have u : Computes (fun i => (s i).oracle) L x
      (fun i => (s i).scanWord (f i) (s i).slotsCount) := by
    apply (h.numberOfSlots hx hs).forNat hx (fun i j => (s i).scanWord (f i) j)
    · have a := Positions.word (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx)
      exact Computes.pair (Natural.const _ hx 0) a hx
    · intro κ p j hj
      apply sized_frame
      · exact ((ht.reindex p).below (fun i => (s (p i)).sumBound (j i))).sized
      · exact permutation_size ((h.dim hx).short.reindex p)
    · intro κ p j hj w hw hi hc hstate
      exact Rates.scanStep (s:=fun i => s (p i)) (r.pull p hi) (hi.seq (h.reindex p)) hw
        (hs.reindex p) ((v.reindex p).after hi) (fun i => ⟨j i,hj i⟩) hc hstate
  have q : Computes (fun i => (s i).oracle) L x
      (fun i => permutationWord ((s i).repairTable.select (f i)).val) := by
    apply u.right.congr
    intro i
    rw [Instance.chosen_final]
  intro κ p a w hw hi hc
  exact q.positions p a hw hi hc
end Rates
end
end BasisSampling.Program.Tape
