import BlockProgram

/-! Products of signed integers, including the empty product.
The partial products have bit length linear in the number of
factors times the largest input bit length. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def intProduct {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :=
  ∏ t : Fin n, if t.val < j then a t else 1

lemma int_mul_step {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    intProduct a (j+1) = intProduct a j * a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 1) =
      (if t.val < j then a t else 1) * (if t = k then a t else 1) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [intProduct,he,prod_mul_distrib]
  simp [k]

lemma int_prod_bound {n b : ℕ} (a : Fin n → ℤ) (h : ∀ i, (a i).natAbs ≤ 2^b)
    (j : ℕ) (hj : j ≤ n) : (intProduct a j).natAbs ≤ 2^(b*n) := by
  have hh : (intProduct a j).natAbs ≤ 2^(b*j) := by
    induction j with
    | zero => simp [intProduct]
    | succ j ih =>
      rw [int_mul_step a j hj,Int.natAbs_mul,Nat.mul_succ,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (h _)
  exact hh.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b hj))

lemma Table.prodInt {a : ∀ i, Fin (f i) → ℤ}
    (h : Table O L x (fun i j => intWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => ∏ j, a i j) := by
  obtain ⟨B,hB,hu⟩ := h.intBound
  have hs := Small.twoPow (hB.mul hn.short)
  have hh : Computes O L x (fun i => intWord (intProduct (a i) (f i))) := by
    apply hn.forNat hx (fun i j => intWord (intProduct (a i) j))
    · apply (Computes.constant O hx (intWord 1)).congr
      intro i; simp [intProduct]
    · intro κ p j hj
      apply int_size
      exact (hs.reindex p).below (fun t => int_prod_bound _ (hu _) _ (hj t))
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).integer
      apply ((hp.integer.mul hv hw).word hw).congr
      intro t; rw [int_mul_step _ _ (hj t)]
  exact hh.integer.congr (fun i => by simp [intProduct])
end
end BasisSampling.Program.Tape
