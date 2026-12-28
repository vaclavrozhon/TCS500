import SortScores

/-! Compare two frames by cross multiplication. If a signed
test ever fails then it fails on its minimizer. Sorting that
minimizer gives an order containing an improving column. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def productZ (O : Subsets n → Bool) (c : Choice I p r) :=
  ∏ j, factorAt O c j

def wins (O : Subsets n → Bool) (τ : Admissible I p r) (c d : Choice I p r) : Bool :=
  decide (2 * |detZ (intFrame τ c)| * productZ O d <
    |detZ (intFrame τ d)| * productZ O c)

lemma productZ_eq (O : Subsets n → Bool) (c : Choice I p r) :
    (productZ O c:ℝ) = factors O c := by simp [productZ,factors]

lemma wins_iff (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c d : Choice I p r) :
    wins O τ c d = true ↔ 2 * |(frame τ c).det| < |(frame τ d).det| := by
  have hc := factors_pos hm ho hp hr c
  have hd := factors_pos hm ho hp hr d
  rw [wins,detZ_eq,detZ_eq,decide_eq_true_eq,←Int.cast_lt (R:=ℝ)]
  simp only [Int.cast_mul,Int.cast_abs,Int.cast_ofNat,productZ_eq,
    intFrame_det hm ho hp hr,abs_mul,abs_of_pos hc,abs_of_pos hd]
  rw [←mul_assoc, mul_assoc (2 * |(frame τ c).det|),mul_assoc |(frame τ d).det|,
    mul_comm (factors O d),mul_lt_mul_iff_left₀ (mul_pos hc hd)]

abbrev Trial (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Axis I p r × Bool × Axis I p r

def signOf (b : Bool) : ℤ := if b then 1 else -1

def candidate (hm : matroid I) (ho : Agrees O I) (τ : Admissible I p r)
    (c : Choice I p r) (u : Trial I p r) : Choice I p r :=
  let S := witness O τ c u.1 (signOf u.2.1)
  Function.update c u.1 (markOrder hm ho p r S,u.2.2)

lemma candidate_iff (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r) (u : Trial I p r) :
    wins O τ c (candidate hm ho τ c u) = true ↔ Improves τ c (candidate hm ho τ c u) := by
  rw [wins_iff hm ho hp hr,Improves]
  exact ⟨fun h => ⟨⟨u.1,_,rfl⟩,h⟩,And.right⟩

lemma locate_signed (hn : 0 < n) (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r)
    (j : Axis I p r) (b : Bool) (S : Subsets n)
    (h : testValue τ (frame τ c) j (signOf b:ℝ) S < 0) :
    ∃ u, wins O τ c (candidate hm ho τ c u) = true := by
  have hs : |signOf b| = 1 := by cases b <;> norm_num [signOf]
  let T := witness O τ c j (signOf b)
  have he : testValue τ (frame τ c) j (signOf b:ℝ) T < 0 :=
    (witness_le hn hm ho hp hr τ c j hs S).trans_lt h
  have hu : testValue τ (frame τ c) j 1 T < 0 ∨ testValue τ (frame τ c) j (-1) T < 0 := by
    rcases b with _|_
    · exact Or.inr (by simpa [signOf] using he)
    · exact Or.inl (by simpa [signOf] using he)
  obtain ⟨i,hi⟩ := locate_column hm hp hr (markOrder hm ho p r T) τ c j T
    (markOrder_nonneg hm ho hp r T) hu
  exact ⟨(j,b,i),(candidate_iff hm ho hp hr τ c _).mpr hi⟩

lemma candidate_exists (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (hr : MaxChain I p r) (τ : Admissible I p r)
    (c : Choice I p r) (h : ¬Stable τ (frame τ c)) :
    ∃ u, wins O τ c (candidate hm ho τ c u) = true := by
  rw [stable_iff hm hp hr] at h
  push Not at h
  obtain ⟨j,S,h⟩ := h
  rcases lt_or_ge (testValue τ (frame τ c) j 1 S) 0 with h'|h'
  · exact locate_signed hn hm ho hp hr τ c j true S (by simpa [signOf] using h')
  · exact locate_signed hn hm ho hp hr τ c j false S (by simpa [signOf] using h h')

end
end BasisSampling.Program.Minimize
