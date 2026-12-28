import IntegralStep

/-! A single integer addresses all the choices in an iterated integral.
The radix of an integration step varies with the number of factors. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def radix (m k : ℕ) := 2*((m+1)*2^k)
lemma radix_pos (m k : ℕ) : 0 < radix m k := by unfold radix; positivity

def paths (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, k => paths m n (k+1) * radix m k

def block (m k z : ℕ) : Fin (radix m k) :=
  ⟨z % radix m k, Nat.mod_lt _ (radix_pos _ _)⟩

def orient (m k z : ℕ) : Fin 2 := (block m k z).divNat
def address (m k z : ℕ) : Fin (m+1) := (block m k z).modNat.divNat
def flags (m k z : ℕ) : Flags k := finFunctionFinEquiv.symm (block m k z).modNat.modNat

lemma sum_split {a b : ℕ} (f : Fin a → Fin b → ℚ) :
    (∑ z : Fin (a*b), f z.divNat z.modNat) = ∑ i, ∑ j, f i j := by
  exact (finProdFinEquiv.symm.sum_comp (fun z => f z.1 z.2)).trans (Fintype.sum_prod_type _)

lemma sum_blocks (m k : ℕ) (f : Fin 2 → Fin (m+1) → Flags k → ℚ) :
    (∑ z : Fin (radix m k), f z.divNat z.modNat.divNat
      (finFunctionFinEquiv.symm z.modNat.modNat)) =
      ∑ d, ∑ i, ∑ t, f d i t := by
  refine (sum_split (fun d j => f d j.divNat (finFunctionFinEquiv.symm j.modNat))).trans ?_
  apply sum_congr rfl
  intro d _
  rw [sum_split (fun i j => f d i (finFunctionFinEquiv.symm j))]
  exact sum_congr rfl (fun i _ => finFunctionFinEquiv.symm.sum_comp (f d i))

lemma sum_paths (m n k : ℕ) (f : Fin 2 → Fin (m+1) → Flags k → ℕ → ℚ) :
    (∑ z : Fin (paths m (n+1) k), f (orient m k z) (address m k z) (flags m k z)
      (z.val / radix m k)) =
      ∑ d, ∑ i, ∑ t, ∑ z : Fin (paths m n (k+1)), f d i t z.val := by
  let g (j : Fin (paths m n (k+1))) (u : Fin (radix m k)) :=
    f u.divNat u.modNat.divNat (finFunctionFinEquiv.symm u.modNat.modNat) j.val
  change (∑ z : Fin (paths m n (k+1) * radix m k), g z.divNat z.modNat) = _
  rw [sum_split g,sum_comm]
  exact sum_blocks m k (fun d i t => ∑ z : Fin (paths m n (k+1)), f d i t z.val)

lemma paths_back (m n k : ℕ) :
    paths m (n+1) k = paths m n k * radix m (k+n) := by
  induction n generalizing k with
  | zero => simp [paths]
  | succ n ih =>
    rw [paths,ih,paths,show k+1+n = k+(n+1) by omega]
    ac_rfl

lemma paths_bound (m n k : ℕ) : paths m n k ≤ 2^((m+2+k+n)*n) := by
  induction n generalizing k with
  | zero => simp [paths]
  | succ n ih =>
    have H : radix m k ≤ 2^(m+2+k) := by
      have h := Nat.lt_two_pow_self (n:=m+1)
      rw [radix,←mul_assoc,pow_add,pow_succ,mul_comm (2^(m+1))]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h.le)
    rw [paths]
    refine (Nat.mul_le_mul (ih (k+1)) H).trans ?_
    rw [←pow_add,Nat.mul_succ]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (by rw [show m+2+(k+1)+n = m+2+k+(n+1) by omega]) (by omega))

end
end BasisSampling.Geometry.Exact.Compute
