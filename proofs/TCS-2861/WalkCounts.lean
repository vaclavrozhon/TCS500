import IntegerDraw

/-! The exact walk can be evaluated with integer arithmetic. The same
denominator works for every entry at a given step. Subtraction in ℕ in
the final correction is exact because the real residual is nonnegative. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Walk
variable {α : Type} [Fintype α] {μ v ρ : α → ℝ} {W : α → α → ℝ}

def records (a : α → ℕ) (D : ℕ) (v : α → ℝ) :=
  ∀ i, (a i:ℝ) = D * v i

lemma records_sum {a : α → ℕ} {D : ℕ} (h : records a D v) (hv : law v) :
    ∑ i, a i = D := by
  have he : ∑ i, (a i:ℝ) = D := by
    unfold records at h
    simp_rw [h,←mul_sum,hv.2,mul_one]
  exact_mod_cast he

lemma records_le {a : α → ℕ} {D : ℕ} (h : records a D v) (hv : law v) (i : α) :
    a i ≤ D := (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
      (records_sum h hv)

def walkCounts (B : ℕ) (w : α → α → ℕ) (a : α → ℕ) : ℕ → α → ℕ
  | 0 => a
  | t+1 => fun i => B * walkCounts B w a t i + ∑ j, w j i * walkCounts B w a t j

lemma walk_counts {B D : ℕ} {w : α → α → ℕ} {a : α → ℕ}
    (hw : ∀ i j, (w i j : ℝ) = B * (W i j / μ i)) (ha : records a D v) (t : ℕ) :
    records (walkCounts B w a t) (D*(2*B)^t) (iterate μ W v t) := by
  induction t with
  | zero => simpa [walkCounts,iterate] using ha
  | succ t ih =>
    intro i
    have hu : ∑ j, (w j i:ℝ) * (walkCounts B w a t j : ℝ) =
        B * (↑(D*(2*B)^t : ℕ) : ℝ) * ∑ j, W j i * (iterate μ W v t j / μ j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hw,ih]
      ring
    rw [walkCounts,iterate,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
    simp only [Nat.cast_mul] at hu ⊢
    rw [hu,ih]
    push_cast
    ring

def remaining (M D q : ℕ) (a b : α → ℕ) (i : α) :=
  2^q*D*a i - (2^q-1)*M*b i

lemma remaining_counts {M D q : ℕ} {a b : α → ℕ}
    (ha : records a M μ) (hb : records b D v)
    (hr : law (residual μ v (dyad q))) :
    records (remaining M D q a b) (M*D) (residual μ v (dyad q)) := by
  intro i
  have hq : (1:ℕ) ≤ 2^q := Nat.one_le_two_pow
  have he : (↑(2^q*D*a i : ℕ) : ℝ) - ↑((2^q-1)*M*b i : ℕ)
      = ↑(M*D : ℕ) * residual μ v (dyad q) i := by
    rw [residual,dyad]
    simp only [Nat.cast_mul,Nat.cast_sub hq,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ha i,hb i]
    field_simp
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (M*D)) (hr.1 i)
  rw [←he,sub_nonneg] at hp
  have hle : (2^q-1)*M*b i ≤ 2^q*D*a i := by exact_mod_cast hp
  rw [remaining,Nat.cast_sub hle,he]

def asTable (fallback : α) (xs : List α) (hu : xs.Nodup) (hall : ∀ x, x ∈ xs)
    {a : α → ℕ} {D : ℕ} (hd : 0 < D) (hv : law v) (h : records a D v) : Table v := by
  classical
  have he : (xs.map a).sum = D := by
    rw [←List.sum_toFinset _ hu,show xs.toFinset = univ by ext i; simp [hall i],records_sum h hv]
  exact ⟨xs,fallback,a,hu,hall,he.symm ▸ hd,fun i => by rw [he,h]⟩

lemma size_asTable (fallback : α) (xs : List α) (hu : xs.Nodup) (hall : ∀ x, x ∈ xs)
    {a : α → ℕ} {D : ℕ} (hd : 0 < D) (hv : law v) (h : records a D v) :
    (asTable fallback xs hu hall hd hv h).size = D := by
  classical
  change (xs.map a).sum = D
  rw [←List.sum_toFinset _ hu,show xs.toFinset = univ by ext i; simp [hall i],records_sum h hv]

lemma table_bits {M B D m b d : ℕ} (t : ℕ) (hm : M ≤ 2^m) (hb : B ≤ 2^b)
    (hd : D ≤ 2^d) :
    Nat.clog 2 (M*(D*(2*B)^t)) ≤ m+(d+(1+b)*t) := by
  rw [Nat.clog_le_iff_le_pow (by decide),pow_add,pow_add,pow_mul,pow_add,pow_one]
  exact Nat.mul_le_mul hm (Nat.mul_le_mul hd
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hb) _))

end BitsDraw
end
end BasisSampling.Program
