import CarryLaw

/-! Computing a carry or a borrow from arbitrary input fields.
A single bit of mutable data suffices in addition to the loop index. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
namespace Natural

variable {m : ι → ℕ}
theorem ripple (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x)
    (hm : Unary O L x m) (c : ℕ → ℕ → ℕ → Bool) (u : Bool → Bool → Bool → Bool)
    (zero : ∀ a b, c a b 0 = false)
    (next : ∀ a b j, c a b (j+1) = u (a.testBit j) (b.testBit j) (c a b j)) :
    Gate O L x (fun i => c (f i) (g i) (m i)) := by
  apply hm.forNat hx (fun i j => [c (f i) (g i) j])
  · apply (Computes.constant O hx [false]).congr
    intro i; simp [zero]
  · intro κ p j _
    exact Short.const _ 1
  · intro κ p j _ w hw hi hc hs
    have a := ((h.reindex p).after hi).bit hw hc
    have b := ((k.reindex p).after hi).bit hw hc
    exact (a.three b hs hw u).cong (fun i => (next _ _ _).symm)

lemma carryBit (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x)
    (hm : Unary O L x m) : Gate O L x (fun i => carry (f i) (g i) (m i)) :=
  h.ripple k hx hm carry majority (by simp [carry,Nat.mod_one]) carry_next

lemma borrowBit (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x)
    (hm : Unary O L x m) : Gate O L x (fun i => borrow (f i) (g i) (m i)) :=
  h.ripple k hx hm borrow (fun a b c => majority (!a) b c) (by simp [borrow,Nat.mod_one]) borrow_next

lemma less (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Gate O L x (fun i => decide (f i < g i)) := by
  apply (h.borrowBit k hx ((h.width hx).add (k.width hx) hx)).cong
  intro i
  have ha : f i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : g i < 2 ^ ((f i).log2+1+((g i).log2+1)) :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [borrow,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

end Natural
end
end BasisSampling.Program.Tape
