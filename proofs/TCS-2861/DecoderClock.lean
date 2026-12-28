import TrialSize
import MachineInterface

/-! The number of fair bits in a trial and the whole retry loop
are now paid for. Only the clocks of the two specified deterministic
programs enter the two remaining rare-branch premises. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}
open Rare BitsDraw

lemma poly_lower (a b L : ℕ) : (1:ℝ) ≤ poly a b L := by
  have hh : 0 < poly a b L := by unfold poly; positivity
  exact_mod_cast (show 1 ≤ poly a b L from hh)

lemma five_lower (L : ℕ) : (5:ℕ) ≤ 5*(L+2)^2 :=
  Nat.le_mul_of_pos_right _ (by positivity)

set_option maxRecDepth 3000 in
lemma pay_decoder (L a b K s d k : ℕ)
    (hs : Scale (L+2) K s) (hd : Scale (L+2) K d)
    (hk : k ≤ 2^(624*(L+2)^2)) :
    2*(s:ℝ) + drawCost k d ≤ costly a b (max K 624 + 5) L := by
  let v : ℝ := 2^(max K 624 * (L+2)^2)
  have sw : (s:ℝ) ≤ v := by
    unfold v
    exact_mod_cast (show s ≤ _ from hs.mono (le_max_left K 624))
  have dw : (d:ℝ) ≤ v := by
    unfold v
    exact_mod_cast (show d ≤ _ from hd.mono (le_max_left K 624))
  have kw : (k:ℝ) ≤ v := by
    unfold v
    have hh : Scale (L+2) 624 k := hk
    exact_mod_cast (show k ≤ _ from hh.mono (le_max_right K 624))
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have hp := poly_lower a b L
  have h₀ := five_lower L
  calc
    _ ≤ v*32 := by unfold drawCost; linarith only [hv,sw,dw,kw]
    _ ≤ 2^((max K 624 + 5)*(L+2)^2) := by
      rw [Nat.add_mul,pow_add]
      exact mul_le_mul_of_nonneg_left
        (le_trans (show (32:ℝ) ≤ 2^(5:ℕ) by norm_num) (pow_le_pow_right₀ (by norm_num) h₀)) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

variable {Q R S : Type}
def Executions (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hm : matroid I) (hp : Promised I p) :=
  let r := chainOrder I p
  let τ := BitsDraw.ref I p r
  let hr := maximal_order hm hp
  ∃ (c : Choice I p r) (hn : (frame τ c).det ≠ 0) (hs : Stable τ (frame τ c))
    (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let z := counted hm hp hr τ c hn hs
    let x := encode p
    let q := precise x
    let t := z.table hm hp hr q xs hu hall
    Draw A (ask I) x false (z.approx q) (poly a b x.length) ∧
    ∃ (y : Bits) (v : Bool) (s d : ℕ),
      Exec U (ask I) (buffer x false []) (state y v t.bits []) s ∧
      Decoder P (ask I) t y v d ∧ Scale (x.length+2) K s ∧ Scale (x.length+2) K d

theorem reduce_to_executions [Fintype Q] [Fintype R] [Fintype S]
    (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p), Executions A U P a b K I p hm hp) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_programs A U P a b (max K 624+5)
  intro n hn I p hm hp
  obtain ⟨c,hc,hs,xs,hu,hall,ha,y,v,s,d,he,hd,hs',hd'⟩ := h n hn I p hm hp
  refine ⟨c,hc,hs,xs,hu,hall,ha,y,v,s,d,he,hd,pay_decoder _ _ _ _ _ _ _ hs' hd' ?_⟩
  exact trial_size _ c hm hp (maximal_order hm hp) hc hs xs hu hall

end Polar
end
end BasisSampling.Program
