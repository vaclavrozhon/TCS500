import IntegralIndex

/-! A path stores a fixed number of inequalities, one new factor at
each level, the product of multipliers, and the unused high digits
of the path index. The evaluator adds the final scores of all paths. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

structure Packet (m : ℕ) where
  dim : ℕ
  degree : ℕ
  p : ArrayOf dim m
  a : ArrayOf dim degree
  scale : ℚ
  code : ℕ

namespace Packet

def move (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (s : ℚ)
    (d : Fin 2) (j : Fin (m+1)) (t : Flags k) (u : ℕ) : Packet m :=
  let h := endpoint p d j
  ⟨n,k+1,substitute p h,nextFactors a t h,s * multiplier p a d j t,u⟩

def step : Packet m → Packet m
  | ⟨0,k,p,a,s,z⟩ => ⟨0,k,p,a,s,z⟩
  | ⟨_n+1,k,p,a,s,z⟩ =>
    move p a s (orient m k z) (address m k z) (flags m k z) (z / (radix m k))

def score (q : Packet m) : ℚ :=
  if ∀ i, 0 ≤ (q.p i).bias then q.scale * ∏ j, (q.a j).bias else 0

def start (p : ArrayOf n m) (z : ℕ) : Packet m :=
  ⟨n,0,p,Fin.elim0,1,z⟩

lemma dim_step (q : Packet m) : q.step.dim = q.dim - 1 := by
  obtain ⟨_|n,k,p,a,s,z⟩ := q <;> rfl

lemma degree_step (q : Packet m) (hq : 0 < q.dim) : q.step.degree = q.degree+1 := by
  obtain ⟨_|n,k,p,a,s,z⟩ := q
  · exact False.elim (Nat.lt_irrefl _ hq)
  · rfl

lemma trace_shape (p : ArrayOf n m) (z j : ℕ) (hj : j ≤ n) :
    (step^[j] (start p z)).dim = n-j ∧ (step^[j] (start p z)).degree = j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨e,h⟩ := ih (by omega)
    rw [Function.iterate_succ_apply',dim_step,e,degree_step _ (by rw [e];omega),h]
    omega

lemma sum_score (p : ArrayOf n m) (a : ArrayOf n k) (s : ℚ) :
    (∑ z : Fin (paths m n k), score (step^[n] (⟨n,k,p,a,s,z⟩ : Packet m))) =
      s * integralValue p a := by
  induction n generalizing k s with
  | zero =>
    have e : (∀ u ∈ data p, 0 ≤ u.bias) ↔ ∀ i, 0 ≤ (p i).bias := by
      simp [data]
    change (∑ z : Fin 1, score (⟨0,k,p,a,s,z⟩ : Packet m)) = _
    rw [Fin.sum_univ_one]
    simp only [score,integralValue,compute,e,
      ← List.ofFn_comp',List.prod_ofFn]
    split <;> simp_all
  | succ n ih =>
    simp only [Function.iterate_succ_apply,step]
    rw [sum_paths m n k (fun d j t u => score (step^[n] (move p a s d j t u))),
      integral_step,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    unfold move
    rw [ih,mul_assoc]
    rfl

theorem volume_paths (p : ArrayOf n m) :
    (∑ z : Fin (paths m n 0), score (step^[n] (start p z))) = volumeOf (data p) := by
  have he := sum_score p (k:=0) Fin.elim0 1
  simpa only [start,one_mul,integralValue,List.ofFn_zero,volumeOf] using he

end Packet
end
end BasisSampling.Geometry.Exact.Compute
