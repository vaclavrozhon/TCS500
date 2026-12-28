import IntegralPath

/-! Uniform bounds for all intermediate states of a single path.
A projection increases the size bound on a coefficient linearly.
The multiplier also accounts for the product of leading coefficients. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}
variable {b : ℕ}

lemma endpoint_bits {p : ArrayOf (n+1) m} (hp : ∀ i, (p i).Bounded b)
    (d : Fin 2) (j : Fin (m+1)) : (endpoint p d j).Bounded (2*b+1) := by
  have hw : (Row.scalar (n:=n) (wall d)).Bounded (2*b+1) := by
    apply Row.Bounded.scalar
    unfold wall
    split
    · exact Fits.two.mono (by omega)
    · exact Fits.two.neg.mono (by omega)
  cases j using Fin.cases with
  | zero => exact hw
  | succ i =>
    simp only [endpoint,Fin.cons_succ]
    split
    · exact (hp i).root
    · exact hw

lemma next_bits {a : ArrayOf (n+1) k} (ha : ∀ i, (a i).Bounded b)
    {h : Row n} (hh : h.Bounded (2*b+1)) (t : Flags k) (j : Fin (k+1)) :
    (nextFactors a t h j).Bounded (2*b+1) := by
  cases j using Fin.cases with
  | zero => exact hh
  | succ i =>
    simp only [nextFactors,Fin.cons_succ,remaining]
    split
    · exact hh
    · exact (ha i).drop.mono (by omega)

lemma product_bits {ι : Type} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i, Fits b (f i)) :
    Fits (s.card*b) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Fits.one _
  | @insert a s hs ih =>
    rw [prod_insert hs,card_insert_of_notMem hs,add_mul,one_mul,mul_comm (f a)]
    exact ih.mul (hf a)

lemma selected_le (t : Flags k) : selected t ≤ k := by
  have h : selected t ≤ ∑ _ : Fin k, 1 := sum_le_sum (by intro i _; split <;> decide)
  simpa using h

lemma multiplier_bits (p : ArrayOf (n+1) m) {a : ArrayOf (n+1) k}
    (ha : ∀ i, (a i).Bounded b) (d : Fin 2) (j : Fin (m+1)) (t : Flags k) :
    Fits (k*b+(k+1)) (multiplier p a d j t) := by
  have hf : Fits (k*b) (leading a t) := by
    unfold leading
    rw [show k*b = (univ : Finset (Fin k)).card*b by simp]
    apply product_bits
    intro i
    split
    · exact (ha i).2 0
    · exact Fits.one _
  have hn : Fits (k+1) ((selected t:ℚ)+1) := by
    rw [← Nat.cast_succ]
    exact (Fits.nat _).mono (Nat.succ_le_succ (selected_le t))
  have hr : Fits (k*b+(k+1)) (factorRate a t) := hf.div hn
  unfold multiplier
  split
  · split
    · exact hr
    · exact hr.neg
  · exact Fits.zero _

namespace Packet

def Limited (q : Packet m) (b : ℕ) :=
  (∀ i, (q.p i).Bounded b) ∧ (∀ i, (q.a i).Bounded b) ∧ Fits b q.scale

lemma limit_step {q : Packet m} (h : q.Limited b) (hb : 0 < b) (hk : q.degree ≤ n) :
    q.step.Limited (b*(2*n+8)) := by
  have h₀ : 4*b+2 ≤ b*(2*n+8) := by nlinarith
  obtain ⟨_|r,k,p,a,s,z⟩ := q
  · obtain ⟨hp,ha,hs⟩ := h
    exact ⟨fun i => (hp i).mono (by omega),fun i => (ha i).mono (by omega),hs.mono (by omega)⟩
  · change k ≤ n at hk
    have H : b+(k*b+(k+1)) ≤ b*(2*n+8) := by
      nlinarith [Nat.mul_le_mul_right b hk, Nat.mul_le_mul_left k hb]
    change (∀ i, (p i).Bounded b) ∧ (∀ i, (a i).Bounded b) ∧ Fits b s at h
    obtain ⟨hp,ha,hs⟩ := h
    have he := endpoint_bits hp (orient m k z) (address m k z)
    refine ⟨fun i => ((hp i).restrictTo he).mono h₀,
      fun i => (next_bits ha he (flags m k z) i).mono (by omega),?_⟩
    exact (hs.mul (multiplier_bits p ha (orient m k z) (address m k z) (flags m k z))).mono H

lemma limit_trace {p : ArrayOf n m} (hp : ∀ i, (p i).Bounded b) (z j : ℕ) (hj : j ≤ n) :
    (step^[j] (start p z)).Limited ((b+1)*(2*n+8)^j) := by
  induction j with
  | zero =>
    exact ⟨fun i => (hp i).mono (by simp),fun i => Fin.elim0 i,Fits.one _⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact limit_step (ih (by omega)) (by positivity)
      ((trace_shape p z j (by omega)).2.le.trans (by omega))

lemma code_le (q : Packet m) (j : ℕ) : (step^[j] q).code ≤ q.code := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    generalize (step^[j] q) = u
    obtain ⟨_|r,k,p,a,s,z⟩ := u
    · exact le_rfl
    · exact Nat.div_le_self _ _

end Packet
end
end BasisSampling.Geometry.Exact.Compute
