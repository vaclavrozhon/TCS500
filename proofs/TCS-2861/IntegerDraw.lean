import Rejection

/-! An integer table, including zero weights, encodes consecutive
intervals. Each successful code contributes exactly one unit of mass.
The list order is arbitrary so the implementation may enumerate the
states in the order most convenient for the bit algorithm. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Pass Rare
open scoped Classical
variable {α : Type}

def pick (a : α) (w : α → ℕ) : List α → ℕ → α
  | [], _ => a
  | x::xs, i => if i < w x then x else pick a w xs (i-w x)

lemma pick_sum (a : α) (w : α → ℕ) (f : α → ℝ) (xs : List α) :
    (∑ i ∈ range (xs.map w).sum, f (pick a w xs i)) =
      (xs.map (fun x => (w x:ℝ)*f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,sum_range_add]
    have h : ∀ i ∈ range (w x), f (pick a w (x::xs) i) = f x := by
      intro i hi
      rw [pick,if_pos (mem_range.mp hi)]
    rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]
    simp only [pick,show ∀ i, ¬w x + i < w x from fun i => by omega,if_false,Nat.add_sub_cancel_left,ih]

lemma count_codes {W : ℕ} (h : 0 < W) : W ≤ 2^(Nat.clog 2 W) ∧ 2^(Nat.clog 2 W) < 2*W := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  rcases Nat.eq_or_lt_of_le h with e|e
  · subst W
    decide
  · have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) e
    have h₂ := Nat.clog_pos (by decide : 1 < 2) e
    calc
      _ = 2*2^(Nat.clog 2 W).pred := by rw [←pow_succ']; exact congrArg (fun m : ℕ => (2:ℕ)^m) (Nat.succ_pred_eq_of_pos h₂).symm
      _ < _ := Nat.mul_lt_mul_of_pos_left h₁ (by decide)

structure Table [Fintype α] (ν : α → ℝ) where
  xs : List α
  fallback : α
  w : α → ℕ
  unique : xs.Nodup
  all : ∀ a, a ∈ xs
  positive : 0 < (xs.map w).sum
  represents : ∀ a, (w a:ℝ) = (xs.map w).sum * ν a

namespace Table
variable [Fintype α] {ν : α → ℝ} (t : Table ν)
def size := (t.xs.map t.w).sum
def bits := Nat.clog 2 t.size
def select := pick t.fallback t.w t.xs

lemma expectation (f : α → ℝ) :
    (∑ i ∈ range t.size, f (t.select i)) = t.size * ∑ a, ν a * f a := by
  classical
  have hall : t.xs.toFinset = univ := by ext a; simp [t.all a]
  unfold size select
  rw [pick_sum,←List.sum_toFinset _ t.unique,hall,mul_sum]
  exact sum_congr rfl (fun a _ => by rw [t.represents a,mul_assoc])
end Table

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q R : Type} {P : Block 3 Q} {U : Block 3 R} {O : Oracle}
    {ν : Admissible I p r → ℝ} {y u : Bits} {b c : Bool} {d s : ℕ}

def Decoder (P : Block 3 Q) (O : Oracle) (t : Table ν) (y : Bits) (b : Bool) (d : ℕ) :=
  ∀ i, i < 2^t.bits → ∃ t', t' ≤ d ∧
    if i < t.size then ∃ a, Exec P O (state y b 0 (word t.bits i []))
      (ready (t.select i).val a) t'
    else Exec P O (state y b 0 (word t.bits i [])) (state y b t.bits []) t'

def sample (U : Block 3 R) (P : Block 3 Q) := seqBlock U (reject P)

theorem sample_table {t : Table ν} {price : ℝ} (hν : law ν)
    (start : Exec U O (buffer u c []) (state y b t.bits []) s)
    (dec : Decoder P O t y b d)
    (bound : 2*s + drawCost t.bits d ≤ price) :
    Draw (sample U P) O u c ν price := by
  intro z f hf
  let g (i : ℕ) := f (t.select i).val
  let e := ∑ a, ν a * f a.val
  have he : 0 ≤ e := sum_nonneg (fun a _ => mul_nonneg (hν.1 a) (hf a.val))
  have h : decodeSpec P O (masksOut f) y b t.bits d t.size g := by
    intro i hi
    obtain ⟨t',ht,h⟩ := dec i hi
    by_cases hw : i < t.size
    · rw [if_pos hw] at h
      obtain ⟨a,ha⟩ := h
      refine ⟨_,t',ha,ht,?_⟩
      rw [if_pos hw]
      exact ⟨rfl,(t.select i).val,a,rfl,rfl⟩
    · rw [if_neg hw] at h
      refine ⟨_,t',h,ht,?_⟩
      rw [if_neg hw]
  have hw := count_codes t.positive
  have hr := reject_rule (z:=z) hw.1 hw.2.le he (g:=g) (fun _ _ => hf _)
    (t.expectation (fun a => f a.val)) h
  apply ((start z _ (BitsDraw.due_nn z t.bits d he)).seq hr).increase
  unfold BitsDraw.due spend e
  linarith only [mul_le_mul_of_nonneg_right bound (fee_nonneg z)]

end BitsDraw
end
end BasisSampling.Program
