import InputRows

/-! Rational data in the input coordinates. The bit bound applies
uniformly to all candidate frames, including intermediate frames of
the determinant search. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open Geometry Geometry.Exact Geometry.Exact.Compute
variable {d : ℕ}

def slackQ (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) : ℚ :=
  (rk I S:ℚ) - ∑ i ∈ S, p i
def changeQ (σ τ : Admissible I p r) (i j : Axis I p r) : ℚ :=
  intTransform σ τ i j
def frameQ (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) : ℚ :=
  changeQ τ (c j).1 i (c j).2 * (slackQ I p (pre (c j).1.val (c j).2.val))⁻¹

@[simp] lemma slackQ_eq (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    (slackQ I p S:ℝ) = slack I p S := by simp [slackQ,slack]
@[simp] lemma changeQ_eq (σ τ : Admissible I p r) (i j : Axis I p r) :
    (changeQ σ τ i j:ℝ) = transform σ τ i j := by
  rw [←int_map,changeQ,Rat.cast_intCast]
  rfl
@[simp] lemma frameQ_eq (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    (frameQ τ c i j:ℝ) = frame τ c i j := by
  change _ = cellMap (c j).1 τ i (c j).2
  rw [cellMap,Matrix.mul_diagonal,length,frameQ,Rat.cast_mul,Rat.cast_inv,slackQ_eq,changeQ_eq]

def rowBudget (m : ℕ) := m + m*(m+1) + 1

lemma input_bits (p : Fin n → ℚ) (i : Fin n) : Fits (N p) (p i) := by
  have hh : (ratBits (p i)).length ≤ N p := by
    have hu := Finset.single_le_sum (f:=fun i => (ratBits (p i)).length)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [N,encode,List.length_append,List.length_flatten,List.map_ofFn,List.sum_ofFn,
        Function.comp_def]
    omega
  have h : (p i).num.natAbs.log2+1 ≤ (ratBits (p i)).length := by
    simp [ratBits,intBits,codeNat,pack,bin]
    omega
  refine ⟨Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (h.trans hh)),?_⟩
  exact ((Nat.le_of_dvd (denom_pos p) (one_denom p i)).trans (denom_le p)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold N; omega))

lemma slackQ_bits (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :
    Fits (rowBudget (N p)) (slackQ I p S) := by
  have h : rk I S ≤ n := by
    unfold rk
    apply Finset.sup_le
    intro A _
    exact (card_le_univ A).trans_eq (Fintype.card_fin n)
  have hc := (card_le_univ S).trans_eq (Fintype.card_fin n)
  have hh := Fits.sum S p (fun i _ => input_bits p i)
  exact ((Fits.nat _).sub hh).mono (Nat.add_le_add_right
    (Nat.add_le_add (h.trans ((Nat.le_succ n).trans (n_le_N p))) (Nat.mul_le_mul_right _ (hc.trans ((Nat.le_succ n).trans (n_le_N p))))) _)

lemma changeQ_bits (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (i j : Axis I p r) : Fits 0 (changeQ σ τ i j) := by
  have h := transform_bound hm hp σ τ i j
  rw [←changeQ_eq,changeQ,Rat.cast_intCast] at h
  have ht : |intTransform σ τ i j| ≤ 1 := by exact_mod_cast h
  have hn : (intTransform σ τ i j).natAbs ≤ 1 := by rw [abs_le] at ht; omega
  constructor
  · simpa [changeQ] using hn
  · simp [changeQ]

lemma frameQ_bits (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r)
    (c : Choice I p r) (i j : Axis I p r) : Fits (rowBudget (N p)) (frameQ τ c i j) :=
  ((changeQ_bits hm hp _ _ _ _).mul (slackQ_bits I p _).inv).mono (by omega)

end Polar
end
end BasisSampling.Program
