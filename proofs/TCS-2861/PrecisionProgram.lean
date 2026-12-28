import InputCube

/-! No accuracy parameter, mixture parameter or preprocessing operation
is supplied to the program. Both branches start with the unchanged input.
A hypothetical expensive branch may have an exponential clock bound. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Rare
open Walk
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
  {Q R : Type} {P : Block 3 Q} {T : Block 3 R}

lemma dimension_le (p : Fin n → ℚ) : n ≤ (encode p).length := by
  have he : n ≤ ∑ i, (ratBits (p i)).length := by
    calc
      _ = ∑ _ : Fin n, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simp [ratBits,codeNat,pack,bin]
        omega
  simp only [encode,List.length_append,List.length_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_def]
  exact he.trans (Nat.le_add_left _ _)

lemma setup_bound (a b L : ℕ) :
    setupTime L ≤ poly (a+100) (b+2) L := by
  calc
    _ ≤ 100*(L+1)^3 := by
      unfold setupTime price
      nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]
    _ ≤ _ := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))

lemma mon_poly {a b L c d M : ℕ} (h : a ≤ c) (k : b ≤ d) (l : L ≤ M) :
    poly a b L ≤ poly c d M :=
  Nat.mul_le_mul (Nat.succ_le_succ h) ((Nat.pow_le_pow_left (Nat.succ_le_succ l) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ k)))

def precise (x : Bits) := (x.length+2)^3
def costly (a b K L : ℕ) : ℝ := (2:ℝ)^(K*(L+2)^2) * poly a b L

lemma uniform_price (a b K n L : ℕ) :
    2*(setupTime L : ℝ) + total ((L+2)^3) (poly a b L) (costly a b K L)
      ≤ poly (factor K (a+100)) (b+2+2) (n+L) := by
  have h : poly a b L ≤ poly (a+100) (b+2) L :=
    mon_poly (by omega) (by omega) le_rfl
  have e : (poly a b L : ℝ) ≤ poly (a+100) (b+2) L := by exact_mod_cast h
  refine (price_bound (K:=K) (by positivity) (setup_bound a b L) e
    (mul_le_mul_of_nonneg_left e (by positivity))).trans ?_
  exact_mod_cast mon_poly le_rfl le_rfl (Nat.le_add_left L n)

def program (P : Block 3 Q) (T : Block 3 R) := seqBlock setup (select P T)

def Branches (P : Block 3 Q) (T : Block 3 R) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) : Prop :=
  ∃ (W : Admissible I p r → Admissible I p r → ℝ) (φ : ℝ) (v : Admissible I p r → ℝ),
    Walk.Flow (stationary I p r) W φ ∧ (inverseGap p : ℝ)⁻¹ ≤ φ ∧ law v ∧
    let x := encode p
    let μ := stationary I p r
    let ν := iterate μ W v (stepsNeeded p (precise x))
    Draw P (ask I) x false ν (poly a b x.length) ∧
    Draw T (ask I) x false (residual μ ν (dyad (precise x))) (costly a b K x.length)

theorem from_branches {a b K : ℕ} (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (h : Branches P T a b K I p r) :
    Samples (program P T) (ask I) (encode p) (orderLaw I p r)
      (poly (factor K (a+100)) (b+2+2) (n+(encode p).length)) := by
  obtain ⟨W,φ,v,hw,hφ,hv,hg⟩ := h
  obtain ⟨hP,hT⟩ := hg
  have st := setup_exec (ask I) (encode p)
  have he : (marks (precise (encode p))).length = precise (encode p) := List.length_replicate
  refine exact_walk hm hp hr hw hφ hv st (c := poly a b (encode p).length)
    (d := costly a b K (encode p).length) (by positivity)
    (by unfold costly; positivity) ?_ ?_ ?_
  · rw [show (marks (((encode p).length+2)^3)).length = precise (encode p) from he]
    exact uniform_price a b K n _
  · rw [show (marks (((encode p).length+2)^3)).length = precise (encode p) from he]
    exact hP
  · rw [show (marks (((encode p).length+2)^3)).length = precise (encode p) from he]
    exact hT

theorem reduce_to_branches [Fintype Q] [Fintype R]
    (P : Block 3 Q) (T : Block 3 R) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
      matroid I → Promised I p → ∃ r, MaxChain I p r ∧ Branches P T a b K I p r) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_orders (program P T) (factor K (a+100)) (b+2+2)
  intro n hn I p hm hp
  obtain ⟨r,hr,hg⟩ := h n hn I p hm hp
  exact ⟨r,hr,from_branches hm hp hr hg⟩

end Rare
end
end BasisSampling.Program
