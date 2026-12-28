import RowBits

/-! A product of s factors has at most 2^s expansion leaves.
The bound counts both rational additions and multiplications by
leading coefficients, including both branches at a zero coefficient. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

lemma constant_bits {a : Factors n} {b : ℕ} (h : FactorsAt b a) :
    Fits (a.length*b) (a.map Row.bias).prod := by
  induction a with
  | nil => exact Fits.one _
  | cons u us ih =>
    have hu := h u (by simp)
    have hv := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    exact (hu.1.mul hv).mono (by rw [Nat.add_mul,one_mul]; omega)

lemma split_bits {F : Leaf n} {a : Factors (n+1)} {b c N : ℕ}
    (hf : ∀ k (z : Factors n), k + z.length ≤ N → FactorsAt b z → Fits c (F k z))
    (ha : FactorsAt b a) (k : ℕ) (z : Factors n)
    (ht : a.length+k+z.length ≤ N) (hz : FactorsAt b z) :
    Fits (2^a.length * (c+b+1) - (b+1)) (expand F a k z) := by
  induction a generalizing k z with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,expand]
    exact (hf k z (by simpa using ht) hz).mono (by omega)
  | cons u us ih =>
    have hu := ha u (by simp)
    have hus : FactorsAt b us := fun v hv => ha v (List.mem_cons_of_mem u hv)
    have hz' : FactorsAt b (u.drop::z) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact hu.drop
      · exact hz v h
    rw [List.length_cons] at ht
    have h₁ := ih hus (k+1) z (by omega) hz
    have h₂ := ih hus k (u.drop::z) (by rw [List.length_cons]; omega) hz'
    rw [expand,List.length_cons]
    apply (((hu.2 0).mul h₁).add h₂).mono
    have hh : b+1 ≤ 2^us.length * (c+b+1) :=
      (show b+1 ≤ c+b+1 by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    rw [pow_succ,Nat.mul_right_comm (2^us.length),Nat.mul_two]
    omega

end Compute
end BasisSampling.Geometry.Exact
