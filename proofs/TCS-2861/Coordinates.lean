import GapModel

/-! A free gap is itself a flat functional. Thus the gap vector in one
order determines it in all others. The change-of-coordinates matrices
have integer entries and their inverses have the same form. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

theorem bounds (hm : matroid I) (hp : Promised I p) (j : Axis I p r) :
    0 < j.val ∧ j.val < n := by
  obtain ⟨hl,ht⟩ := mem_sdiff.mp j.property
  have hn := mem_range.mp hl
  have h₀ : j.val ≠ 0 := by
    intro e
    apply ht
    simp [e,tight]
  have h₁ : j.val ≠ n := fun e => ht (e.symm ▸ Pieces.end_tight hm hp r)
  omega

def atom (σ : Order n) (k : ℕ) (i : Fin n) : ℝ :=
  if (σ i).val = k then 1 else 0
def slope (σ : Admissible I p r) (j : Axis I p r) (i : Fin n) :=
  atom σ.val (j.val-1) i - atom σ.val j.val i

lemma atom_eq (σ : Order n) (k : ℕ) (h : k<n) (i : Fin n) :
    atom σ k i = if σ.symm ⟨k,h⟩ = i then 1 else 0 := by
  unfold atom
  simp only [Equiv.symm_apply_eq]
  simp [Fin.ext_iff,eq_comm]

lemma atom_pairing (σ : Order n) (k : ℕ) (h : k<n) (y : Score n) :
    pairing (atom σ k) y = pos σ y k := by
  unfold pairing pos
  simp [atom_eq σ k h,h]

lemma slope_value (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (j : Axis I p r) (y : Score n) : pairing (slope σ j) y = gaps σ y j := by
  have h := bounds hm hp j
  have he : pairing (slope σ j) y =
      pairing (atom σ.val (j.val-1)) y - pairing (atom σ.val j.val) y := by
    simp [pairing,slope,sub_mul,sum_sub_distrib]
  rw [he,atom_pairing _ _ (by omega),atom_pairing _ _ h.2]
  rfl

lemma atom_sum (σ : Order n) (j k : ℕ) (h : j<n) :
    prefixSum σ (atom σ j) k = if j<k then 1 else 0 := by
  simp [prefixSum,atom_eq σ j h]

lemma slope_sum (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (j : Axis I p r) (k : ℕ) :
    prefixSum σ.val (slope σ j) k = if j.val = k then 1 else 0 := by
  have h := bounds hm hp j
  have he : prefixSum σ.val (slope σ j) k =
      prefixSum σ.val (atom σ.val (j.val-1)) k - prefixSum σ.val (atom σ.val j.val) k := by
    simp [prefixSum,slope,sum_sub_distrib]
  rw [he,atom_sum _ _ _ (by omega),atom_sum _ _ _ h.2]
  split_ifs <;> first | omega | norm_num

lemma slope_flat (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (j : Axis I p r) : Flat I p r (slope σ j) := by
  intro k hk
  rw [←σ.property k hk]
  change prefixSum σ.val (slope σ j) k = 0
  rw [slope_sum hm hp,if_neg]
  exact fun e => (mem_sdiff.mp j.property).2 (e.symm ▸ hk)

theorem restore (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (x : Vector I p r) : gaps σ (score σ x) = x := by
  funext j
  rw [←slope_value hm hp,evaluate]
  simp [eval,col,slope_sum hm hp]

theorem through (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (y : Score n) : gaps σ (score τ (gaps τ y)) = gaps σ y := by
  funext j
  rw [←slope_value hm hp,←slope_value hm hp,invariant (slope_flat hm hp _ _)]

def transform (σ τ : Admissible I p r) : Matrix (Axis I p r) (Axis I p r) ℝ :=
  Matrix.of (fun i j => col τ (slope σ i) j)

lemma coordinates (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (x : Vector I p r) : (transform σ τ).mulVec x = gaps σ (score τ x) := by
  funext j
  rw [←slope_value hm hp,evaluate]
  rfl

theorem inverse (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r) :
    transform σ τ * transform τ σ = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,coordinates hm hp,coordinates hm hp,
    through hm hp,restore hm hp,Matrix.one_mulVec]

end Polar
end
end BasisSampling.Program
