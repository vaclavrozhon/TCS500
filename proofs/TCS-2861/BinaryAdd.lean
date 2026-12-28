import Ripple

/-! Binary addition, comparison and subtraction on the tapes. The
subtraction returns zero when the second argument is larger. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Gate.pickNat {p : ι → Bool} (h : Gate O L x p) (hx : Sized L x)
    (a : Natural O L x f) (b : Natural O L x g) :
    Natural O L x (fun i => if p i then f i else g i) := by
  apply (Computes.choose h hx a b).congr
  intro i
  cases e : p i <;> simp [e]

namespace Natural

lemma add (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i + g i) := by
  apply build hx ((h.width hx).add (k.width hx) hx).succ _ (fun _ => Nat.succ_pos _)
  · intro κ p j _ w hw hi hc
    have a := (h.reindex p).after hi
    have b := (k.reindex p).after hi
    exact ((a.bit hw hc).three (b.bit hw hc) (a.carryBit b hw hc) hw parity).cong
      (fun i => (sum_bit _ _ _).symm)
  · intro i
    have ha : f i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : g i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]; omega

lemma sub (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i - g i) := by
  apply build hx (h.width hx) (fun _ => lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self)
    (fun _ => Nat.succ_pos _)
  intro κ p j _ w hw hi hc
  have a := (h.reindex p).after hi
  have b := (k.reindex p).after hi
  have d := (a.bit hw hc).three (b.bit hw hc) (a.borrowBit b hw hc) hw parity
  apply ((a.less b hw).choose hw (q:=fun _ => false) (Computes.constant _ hw [false]) d).cong
  intro i
  by_cases e : f (p i) < g (p i)
  · simp [e,Nat.sub_eq_zero_of_le e.le]
  · simp [e,difference_bit _ _ _ (le_of_not_gt e)]

lemma equal (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Gate O L x (fun i => decide (f i = g i)) := by
  apply ((h.less k hx).two (k.less h hx) hx (fun a b => !(a || b))).cong
  intro i
  by_cases h₁ : f i < g i
  · simp [h₁,ne_of_lt h₁]
  by_cases h₂ : g i < f i
  · simp [h₂,ne_of_gt h₂]
  simp [show f i = g i by omega]

end Natural
end
end BasisSampling.Program.Tape
