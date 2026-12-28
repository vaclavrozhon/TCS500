import FieldValues

/-! Sums of variable-length vectors of signed integers. For a table
of n integers with at most b bits per entry, every partial sum has
absolute value at most n times 2^b. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def intPrefix {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :=
  ∑ t : Fin n, if t.val < j then a t else 0

lemma int_step {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    intPrefix a (j+1) = intPrefix a j + a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 0) =
      (if t.val < j then a t else 0) + (if t = k then a t else 0) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [intPrefix,he,sum_add_distrib]
  simp [k]

lemma int_bounded {n b : ℕ} (a : Fin n → ℤ) (h : ∀ i, (a i).natAbs ≤ b)
    (j : ℕ) (hj : j ≤ n) : (intPrefix a j).natAbs ≤ j * b := by
  induction j with
  | zero => simp [intPrefix]
  | succ j ih =>
    rw [int_step a j hj,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih (by omega)) (h _))

lemma Small.twoPow (h : Short L f) : Small L (fun i => 2^(f i)) :=
  Small.ofBits (h.add (.const L 1)) (fun _ => Nat.pow_lt_pow_right (by decide) (by omega))

variable {a : ∀ i, Fin (f i) → ℤ}

lemma Table.intBound (h : Table O L x (fun i j => intWord (a i j))) :
    ∃ B, Short L B ∧ ∀ i j, (a i j).natAbs ≤ 2^(B i) := by
  refine ⟨_,h.size,?_⟩
  intro i j
  have hh : intWord (a i j) ∈ List.ofFn (fun t => intWord (a i t)) :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  have le (u : Bits) (l : List Bits) (hu : u ∈ l) : u.length ≤ (rows l).length := by
    induction l with
    | nil => simp at hu
    | cons v l ih =>
      rw [rows_cons,frame_length]
      rcases List.mem_cons.mp hu with rfl|e
      · omega
      · exact (ih e).trans (Nat.le_add_left _ _)
  have he := le _ _ hh
  rw [intWord,List.length_cons,bin_len] at he
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans he))

lemma Table.sumInt (h : Table O L x (fun i j => intWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => ∑ j, a i j) := by
  obtain ⟨B,hB,hu⟩ := h.intBound
  have hs := (Small.ofShort hn.short).mul (Small.twoPow hB)
  have hh : Computes O L x (fun i => intWord (intPrefix (a i) (f i))) := by
    apply hn.forNat hx (fun i j => intWord (intPrefix (a i) j))
    · apply (Computes.constant O hx (intWord 0)).congr
      intro i; simp [intPrefix]
    · intro κ p j hj
      apply int_size
      exact (hs.reindex p).below (fun t => (int_bounded _ (hu _) _ (hj t)).trans
        (Nat.mul_le_mul_right _ (hj t)))
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).integer
      apply ((hp.integer.add hv hw).word hw).congr
      intro t; rw [int_step _ _ (hj t)]
  exact hh.integer.congr (fun i => by simp [intPrefix])

end
end BasisSampling.Program.Tape
