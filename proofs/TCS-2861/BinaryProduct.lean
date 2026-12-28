import BinaryLoop

/-! Multiplication by reading the first factor from the high end.
The accumulator is the product of the prefix and the other factor. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Small.mul (h : Small L f) (k : Small L g) :
    Small L (fun i => f i * g i) := by
  apply Small.ofBits (Short.add h k)
  intro i
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self

lemma Natural.top (h : Natural O L x f) (hx : Sized L x) (hj : Unary O L x g) :
    Gate O L x (fun i => (bin (f i))[g i]?.getD false) :=
  Computes.bitAt h hj hx

lemma Natural.times (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i * g i) := by
  let v := fun i j => high (f i) j * g i
  have e : Natural O L x (fun i => v i (bin (f i)).length) := by
    apply (Computes.length h hx).forValue hx v _ (h.small.mul k.small)
    · intro i j _
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    · intro κ p j hj w hw hi hc hs
      have bit := ((h.reindex p).after hi).top hw hc
      have addend := bit.pickNat hw ((k.reindex p).after hi) (Natural.const _ hw 0)
      apply ((hs.add hs hw).add addend hw).congr
      intro i
      unfold v
      rw [high_step _ _ (hj i),Nat.add_mul,Nat.add_mul]
      split <;> simp
    · simpa only [v,high_zero,zero_mul] using Natural.const O hx 0
  exact e.congr (fun i => by simp [v,high_full])

lemma Natural.pow (h : Natural O L x f) (hx : Sized L x) (k : ℕ) :
    Natural O L x (fun i => f i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Natural.const O hx 1
  | succ k ih => exact (ih.times h hx).congr (fun _ => (pow_succ _ _).symm)
end
end BasisSampling.Program.Tape
