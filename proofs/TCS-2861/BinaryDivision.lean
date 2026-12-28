import BinaryProduct

/-! Long division on the oracle machine. At each bit there are two
possible next quotients. The larger one is taken precisely when its
product with the positive divisor does not exceed the new prefix. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Natural.prefix (h : Natural O L x f) (hx : Sized L x) (hj : Unary O L x g) :
    Natural O L x (fun i => high (f i) (g i)) := by
  apply Natural.build hx (h.width hx)
    (fun _ => lt_of_le_of_lt (Nat.div_le_self _ _) Nat.lt_log2_self) (fun _ => Nat.succ_pos _)
  intro κ p j _ w hw hi hc
  have hn := (h.reindex p).after hi
  have shift := (hn.width hw).sub ((hj.reindex p).after hi) hw
  apply (hn.bit hw (hc.add shift hw)).cong
  intro i
  exact Nat.testBit_add _ _ _

def larger (a b q : ℕ) := (!(decide (b = 0)) && !(decide (a < (q+q+1)*b)))

lemma digit_quotient (a b m : ℕ) (lo : a+a ≤ m) (hi : m ≤ a+a+1) :
    m / b = if larger m b (a/b) then (a/b+a/b+1) else a/b+a/b := by
  by_cases hb : b = 0
  · simp [hb,larger]
  have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have he := Nat.div_add_mod a b
  rw [Nat.mul_comm b (a/b)] at he
  simp only [larger,hb,decide_false,Bool.not_false,Bool.true_and,Bool.not_eq_true',
    decide_eq_false_iff_not]
  split <;> apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,one_mul] at * <;> omega

lemma Natural.div (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i / g i) := by
  let v := fun i j => high (f i) j / g i
  have e : Natural O L x (fun i => v i (bin (f i)).length) := by
    apply (Computes.length h hx).forValue hx v _ h.small
    · intro i j _
      exact (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    · intro κ p j hj w hw hi hc hs
      have m := ((h.reindex p).after hi).prefix hw hc.succ
      have b := (k.reindex p).after hi
      have twice := hs.add hs hw
      have hiq := twice.add (Natural.const _ hw 1) hw
      have ok := (b.equal (Natural.const _ hw 0) hw).two (m.less (hiq.times b hw) hw)
        hw (fun a c => (!a && !c))
      apply (ok.pickNat hw hiq twice).congr
      intro i
      unfold v
      exact (digit_quotient (high (f (p i)) (j i)) (g (p i)) (high (f (p i)) (j i + 1))
        (by rw [high_step _ _ (hj i)]; omega)
        (by rw [high_step _ _ (hj i)]; split <;> omega)).symm
    · simpa only [v,high_zero,Nat.zero_div] using Natural.const O hx 0
  exact e.congr (fun i => by simp [v,high_full])

lemma Natural.mod (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i % g i) := by
  apply (h.sub (k.times (h.div k hx) hx) hx).congr
  intro i
  have := Nat.div_add_mod (f i) (g i)
  omega
end
end BasisSampling.Program.Tape
