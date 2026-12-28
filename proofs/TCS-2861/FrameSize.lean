import FrameTest
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! Initial and worst-case determinant sizes in terms of actual
input length. A frame need only be stored by its chosen columns. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma axis_size (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Fintype.card (Axis I p r) ≤ N p := by
  change Fintype.card ↥(free I p r) ≤ N p
  rw [Fintype.card_coe]
  exact (free_le I p r).trans (n_le_N p)

lemma transform_bound (hm : matroid I) (hp : Promised I p)
    (σ τ : Admissible I p r) (i j : Axis I p r) : |transform σ τ i j| ≤ 1 := by
  obtain ⟨hl,hu⟩ := bounds hm hp i
  change |prefixSum τ.val (slope σ i) j.val| ≤ 1
  have he (k : ℕ) (h : k<n) : prefixSum τ.val (atom σ.val k) j.val =
      if σ.val.symm ⟨k,h⟩ ∈ pre τ.val j.val then 1 else 0 := by
    simp [prefixSum,atom_eq σ.val k h]
  have h : prefixSum τ.val (slope σ i) j.val =
      prefixSum τ.val (atom σ.val (i.val-1)) j.val -
      prefixSum τ.val (atom σ.val i.val) j.val := by
    simp [prefixSum,slope,sum_sub_distrib]
  rw [h,he _ (by omega),he _ hu]
  split_ifs <;> norm_num

lemma column_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) (i j : Axis I p r) : |cellMap σ τ i j| ≤ 2 ^ N p := by
  rw [cellMap,Matrix.mul_diagonal,abs_mul,length,abs_of_pos (inv_pos.mpr (slack_pos hm hp hr σ j))]
  refine (mul_le_of_le_one_left (inv_nonneg.mpr (slack_pos hm hp hr σ j).le)
    (transform_bound hm hp τ σ i j)).trans ((inverse_le (slack_pos hm hp hr σ j)).trans ?_)
  have h : denom p ≤ 2^N p := (denom_le p).trans
    (Nat.pow_le_pow_right (by decide) (by unfold N; omega))
  exact_mod_cast h

lemma frame_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) :
    |(frame τ c).det| ≤ 2 ^ (2 * N p ^ 2) := by
  let d := Fintype.card (Axis I p r)
  have hd : d ≤ N p := axis_size _ _ _
  have hb : (d:ℝ) ≤ 2 ^ N p := by
    exact_mod_cast hd.trans (Nat.lt_two_pow_self (n:=N p)).le
  have hf : (Nat.factorial d:ℝ) ≤ 2 ^ (N p ^ 2) := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hb d).trans (pow_bound hd))
    exact_mod_cast Nat.factorial_le_pow d
  have h := Matrix.det_le (A:=frame τ c) (abv:=AbsoluteValue.abs) (x:=(2:ℝ) ^ N p)
    (fun i j => column_bound hm hp hr (c j).1 τ i (c j).2)
  rw [nsmul_eq_mul] at h
  refine h.trans ?_
  rw [two_mul,pow_add]
  exact mul_le_mul hf (pow_bound hd) (by positivity) (by positivity)

def initial (τ : Admissible I p r) : Choice I p r := fun j => (τ,j)

lemma seed_bound (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) : 1 ≤ |(frame τ (initial τ)).det| * 2^(N p ^ 2) := by
  change 1 ≤ |(cellMap τ τ).det| * 2 ^ (N p ^ 2)
  rw [jacobian hm hp hr]
  exact weight_lower hm hp hr τ.property

end Polar
end
end BasisSampling.Program
