import SignedBinary

/-! Division of signed integers with Lean's Euclidean remainder
convention. The negative case rounds down for a positive divisor. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
variable {a b : ι → ℤ}

lemma signed_quotient (z : ℤ) (d : ℕ) :
    z / (d : ℤ) = if d = 0 then 0 else if z < 0 then
      -((↑((z.natAbs - 1) / d + 1) : ℤ)) else (↑(z.natAbs/d) : ℤ) := by
  cases d with
  | zero => simp
  | succ d =>
    cases z with
    | ofNat n => simp [Int.natCast_ediv]
    | negSucc n =>
      rw [Int.negSucc_ediv_ofNat_succ]
      rw [if_neg (Nat.succ_ne_zero d),if_pos (show Int.negSucc n < 0 by omega),
        show (Int.negSucc n).natAbs = n+1 from rfl, Nat.add_sub_cancel, Int.negSucc_eq]
      simp

namespace Signed

lemma edivNat (h : Signed O L x a) (k : Natural O L x g) (hx : Sized L x) :
    Signed O L x (fun i => (a i) / (g i : ℤ)) := by
  have one := Natural.const O hx 1
  have z := k.equal (Natural.const O hx 0) hx
  have n := ((((h.2.sub one hx).div k hx).add one hx).cast hx).neg hx
  have e := h.1.pickInt hx n ((h.2.div k hx).cast hx)
  apply (z.pickInt hx (.constant _ hx 0) e).congr
  intro i
  simp only [decide_eq_true_eq,signed_quotient]

lemma ediv (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i / b i) := by
  have e := h.edivNat k.2 hx
  apply (k.1.pickInt hx (e.neg hx) e).congr
  intro i
  simp only [decide_eq_true_eq]
  split
  · rw [show ((b i).natAbs : ℤ) = -b i by omega, Int.ediv_neg,neg_neg]
  · rw [show ((b i).natAbs : ℤ) = b i by omega]

lemma sign (h : Signed O L x a) (hx : Sized L x) :
    Signed O L x (fun i => (a i).sign) := by
  have e := h.2.equal (Natural.const O hx 0) hx
  apply (h.1.pickInt hx (.constant _ hx (-1))
    (e.pickInt hx (.constant _ hx 0) (.constant _ hx 1))).congr
  intro i
  simp only [decide_eq_true_eq]
  split
  · exact (Int.sign_eq_neg_one_of_neg (by omega)).symm
  split
  · rw [show a i = 0 by omega]; rfl
  · exact (Int.sign_eq_one_of_pos (by omega)).symm

end Signed
end
end BasisSampling.Program.Tape
