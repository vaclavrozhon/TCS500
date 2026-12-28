import SubsetOracle

/-! Retain the best prefix so far, starting with the empty set.
The stopping time is fixed in advance. Even a zero cut after we
have found the minimum does not change the answer. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

def better (f : Subsets n → ℤ) (S T : Subsets n) :=
  if f S ≤ f T then S else T

lemma eval_better (f : Subsets n → ℤ) (S T : Subsets n) :
    f (better f S T) = min (f S) (f T) := by
  simp only [better,apply_ite f,min_def]

def scan (f : Subsets n → ℤ) (σ : Order n) : ℕ → Subsets n
  | 0 => ∅
  | j+1 => better f (scan f σ j) (pre σ (j+1))

lemma scan_le (f : Subsets n → ℤ) (σ : Order n) {i j : ℕ} (h : i ≤ j) :
    f (scan f σ j) ≤ f (pre σ i) := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero h; simp [this,scan]
  | succ j ih =>
    rw [scan,eval_better f]
    rcases Nat.eq_or_lt_of_le h with he|hl
    · rw [he]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (Nat.le_of_lt_succ hl))

def optimize (f : Subsets n → ℤ) : ℕ → Frame n × Subsets n
  | 0 => (Frame.start n,∅)
  | k+1 =>
    let z := optimize f k
    (z.1.next (oracle f z.1),better f z.2 (scan f (arrange z.1) n))

lemma first (f : Subsets n → ℤ) (k : ℕ) :
    (optimize f k).1 = run (oracle f) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [optimize,run,ih]

lemma best_le (f : Subsets n → ℤ) {k l j : ℕ} (h : k < l) (hj : j ≤ n) :
    f (optimize f l).2 ≤ f (pre (arrange (run (oracle f) k)) j) := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp only [optimize,eval_better f,first]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|hl
    · subst k
      exact (min_le_right _ _).trans (scan_le _ _ hj)
    · exact (min_le_left _ _).trans (ih hl)

def solve (f : Subsets n → ℤ) (B : ℕ) :=
  (optimize f (rounds n (scale n B))).2

theorem minimum (hn : 0 < n) (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    f (solve f B) ≤ f S := by
  obtain ⟨k,hk,j,hj,h⟩ := hits hn hf hB S
  exact (best_le _ hk hj).trans h

end
end BasisSampling.Program.Minimize
