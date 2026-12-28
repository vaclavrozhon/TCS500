import CounterMath

/-! Binary to unary conversion when the decoded value itself is short.
Only the ground set size is decoded this way. The lengths and the
values of the rational fields can have very different magnitudes. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare

def high (n j : ℕ) := n / 2^(n.log2+1-j)
lemma bin_len (n : ℕ) : (bin n).length = n.log2+1 := by simp [bin]
lemma high_zero (n : ℕ) : high n 0 = 0 := Nat.div_eq_of_lt Nat.lt_log2_self
lemma high_full (n : ℕ) : high n (bin n).length = n := by simp [high,bin_len]
lemma high_step (n j : ℕ) (hj : j < (bin n).length) :
    high n (j+1) = high n j + high n j + if (bin n)[j]?.getD false then 1 else 0 := by
  rw [bin_len] at hj
  have hb : (bin n)[j]? = some (n.testBit (n.log2-j)) := by
    unfold bin
    rw [List.getElem?_map,List.getElem?_reverse (by simpa using hj),
      List.length_range,List.getElem?_range (by omega)]
    rfl
  have hd : high n (j+1) / 2 = high n j := by
    unfold high
    rw [Nat.div_div_eq_div_mul,←pow_succ,show n.log2+1-(j+1)+1=n.log2+1-j by omega]
  have he : n / 2^(n.log2-j) = high n (j+1) := by
    unfold high; rw [show n.log2+1-(j+1) = n.log2-j by omega]
  rw [hb,Option.getD_some,Nat.testBit_eq_decide_div_mod_eq,he]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

lemma Computes.smallNat (h : Computes O L x (fun i => bin (f i))) (hx : Sized L x)
    (hf : Short L f) : Unary O L x f := by
  have g : Unary O L x (fun i => high (f i) (bin (f i)).length) := by
    apply (h.length hx).forNat hx (fun i j => marks (high (f i) j))
    · simp only [high_zero]
      exact Computes.constant O hx []
    · intro κ p j _
      exact marks_size ((hf.reindex p).below (fun _ => Nat.div_le_self _ _))
    · intro κ p j hj w hw hi hc hs
      have hh : Unary (fun t => O (p t)) (fun t => L (p t)) w
          (fun t => high (f (p t)) (j t)) := hs
      have bit := (hi.seq (h.reindex p)).bitAt hc hw
      have v : Unary (fun t => O (p t)) (fun t => L (p t)) w
          (fun t => if (bin (f (p t)))[j t]?.getD false then 1 else 0) := by
        apply (bit.choose hw (Computes.constant _ hw [false]) (Computes.constant _ hw [])).congr
        intro t; by_cases e : (bin (f (p t)))[j t]?.getD false = true <;> simp [e,marks]
      exact ((hh.add hh hw).add v hw).congr (fun t => (high_step _ _ (hj t)).symm)
  exact g.congr (fun _ => high_full _)

end
end BasisSampling.Program.Tape
