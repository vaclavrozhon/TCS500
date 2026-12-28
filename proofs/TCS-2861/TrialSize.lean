import VolumeScale

/-! Uniform bit bounds for the transition counts, for the number
of lazy steps and for a complete trial of the repair table.
L is the actual length of the encoded machine input. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Rare BitsDraw

lemma order_scale (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Scale (N p) 1 (Fintype.card (Admissible I p r)) := by
  have hh : Fintype.card (Admissible I p r) ≤ Fintype.card (Order n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  apply (Scale.expo (show n^2 ≤ 1*N p^2 by
    rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_of_succ_le (n_le_N p)) _)).weaken
  exact hh.trans (card_bound n)

lemma steps_scale (p : Fin n → ℚ) : Scale (N p) 48 (stepsNeeded p (precise (encode p))) := by
  have hm : 1 ≤ N p := by unfold N; omega
  have h := Scale.self hm
  have hb : Scale (N p) 16 65536 :=
    (Scale.expo (show 16 ≤ 16*N p^2 from Nat.le_mul_of_pos_right _ (by positivity))).weaken
      (by decide)
  have hc : Scale (N p) 3 (precise (encode p)) :=
    (h.weaken (show (encode p).length+2 ≤ N p by unfold N; omega)).pow 3
  have hd := (Scale.small hm 4).mul (h.pow 2)
  have he := (Scale.small hm 2).mul ((hd.add hm hc).add hm (Scale.small hm 1))
  exact (he.mul ((hb.mul (h.pow 3)).pow 2)).mono (by decide)

lemma denom_scale (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Scale (N p) 106 (denomBits (Fintype.card (Axis I p r)) (N p)
      (Fintype.card (Admissible I p r))) := by
  have h := order_scale I p r
  have hm : 1 ≤ N p := by unfold N; omega
  have ha := Scale.matrix hm (axis_size I p r) h
  have hb := ha.mul (h.mul h)
  unfold denomBits
  exact hb.mono (by decide)

lemma target_scale (p : Fin n → ℚ) :
    Scale (N p) 6 (n^2 + 2*N p^2*2^(n^2)) := by
  have hm : 1 ≤ N p := by unfold N; omega
  have h := Scale.self hm
  have hn := Nat.le_of_succ_le (n_le_N p)
  have e := Scale.expo (show n^2 ≤ 1*N p^2 by
    rw [one_mul]; exact Nat.pow_le_pow_left hn _)
  have ha := (h.weaken hn).pow 2
  have hb := ((Scale.small hm 2).mul (h.pow 2)).mul e
  have hh := ha.add hm hb
  exact hh.mono (by decide)

lemma input_scale (p : Fin n → ℚ) : N p ≤ 2*((encode p).length+2) := by
  have h := dimension_le p
  unfold N
  omega

variable (τ : Admissible I p r) (c : Choice I p r)
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))

theorem denominator_size :
    (counted hm hp hr τ c hn hs).B ≤ 2^(2^(424*((encode p).length+2)^2)) :=
  (counted_bound τ c hm hp hr hn hs).1.trans (Nat.pow_le_pow_right (by decide)
    ((denom_scale I p r).transfer (input_scale p)))

theorem trial_size (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs) :
    let t := counted hm hp hr τ c hn hs
    let x := encode p
    (t.table hm hp hr (precise x) xs hu hall).bits ≤ 2^(624*(x.length+2)^2) := by
  have h := (counted hm hp hr τ c hn hs).repair_bits hm hp hr
    (precise (encode p)) xs hu hall (counted_bound τ c hm hp hr hn hs).1
  have h₀ : 1 ≤ N p := by unfold N; omega
  have hh := (Scale.one.add h₀ (denom_scale I p r)).mul (steps_scale p)
  have he := ((target_scale p).add h₀ hh).transfer (input_scale p)
  exact h.trans (show Scale ((encode p).length+2) 624 _ from he.mono (by decide))

end Polar
end
end BasisSampling.Program
