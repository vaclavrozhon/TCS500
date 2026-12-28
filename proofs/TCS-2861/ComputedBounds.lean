import RationalRows

/-! Computable endpoint sets. Duplicate rational rows are discarded
before summation. The extra bounds are valid on the rounded tiles and
remain valid in every lower-dimensional projection. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

abbrev RegionData (n : ℕ) := Finset (Row n)
def lower (p : RegionData (n+1)) : RegionData n :=
  insert (Row.scalar (-2)) ((p.filter fun u => 0 < u.coef 0).image Row.root)
def upper (p : RegionData (n+1)) : RegionData n :=
  insert (Row.scalar 2) ((p.filter fun u => u.coef 0 < 0).image Row.root)
def face (p : RegionData (n+1)) (h : Row n) : RegionData n :=
  p.image (Row.restrictTo h)

noncomputable section
open scoped Classical
def feasible (p : RegionData n) : Set (Vec n) := {x | ∀ u ∈ p, 0 ≤ u.val x}
def caged (p : RegionData n) := ∀ x ∈ feasible p, ∀ i, |x i| ≤ 2
def functions (s : RegionData n) := s.image Row.val

lemma face_eq (p : RegionData (n+1)) (h : Row n) :
    feasible (face p h) = onGraph (feasible p) h.val := by
  ext y
  simp [feasible,face,onGraph]

lemma face_caged {p : RegionData (n+1)} (hc : caged p) (h : Row n) :
    caged (face p h) := by
  intro x hx i
  rw [face_eq] at hx
  simpa only [put_succ] using hc (put (h.val x) x) hx i.succ

lemma lower_iff (p : RegionData (n+1)) (y : Vec n) (t : ℝ) :
    (∀ f ∈ functions (lower p), f y ≤ t) ↔
      -2 ≤ t ∧ ∀ u ∈ p, 0 < u.coef 0 → u.root.val y ≤ t := by
  simp [functions,lower]
  intro _
  constructor
  · exact fun h u hu ha => h _ u hu ha rfl
  · rintro h _ u hu ha rfl
    exact h u hu ha

lemma upper_iff (p : RegionData (n+1)) (y : Vec n) (t : ℝ) :
    (∀ f ∈ functions (upper p), t ≤ f y) ↔
      t ≤ 2 ∧ ∀ u ∈ p, u.coef 0 < 0 → t ≤ u.root.val y := by
  simp [functions,upper]
  intro _
  constructor
  · exact fun h u hu ha => h _ u hu ha rfl
  · rintro h _ u hu ha rfl
    exact h u hu ha

lemma hasRoot (u : Row (n+1)) (y : Vec n) (hn : u.coef 0 ≠ 0) :
    (u.coef 0:ℝ) * u.root.val y = - u.drop.val y := by
  have ha : (u.coef 0:ℝ) ≠ 0 := by exact_mod_cast hn
  simp [Row.root,ha]

lemma test_above (u : Row (n+1)) (y : Vec n) (t : ℝ) (ha : 0 < u.coef 0) :
    0 ≤ u.val (put t y) ↔ u.root.val y ≤ t := by
  have he : 0 < (u.coef 0:ℝ) := by exact_mod_cast ha
  rw [Row.at_head]
  constructor
  · intro H
    by_contra! h
    linarith [hasRoot u y ha.ne',mul_lt_mul_of_pos_left h he]
  · intro h
    linarith [hasRoot u y ha.ne',mul_le_mul_of_nonneg_left h he.le]

lemma test_below (u : Row (n+1)) (y : Vec n) (t : ℝ) (ha : u.coef 0 < 0) :
    0 ≤ u.val (put t y) ↔ t ≤ u.root.val y := by
  have he : (u.coef 0:ℝ) < 0 := by exact_mod_cast ha
  rw [Row.at_head]
  constructor
  · intro H
    by_contra! h
    linarith [hasRoot u y ha.ne,mul_lt_mul_of_neg_left h he]
  · intro h
    linarith [hasRoot u y ha.ne,mul_le_mul_of_nonpos_left h he.le]

lemma all_aff (s : RegionData n) : ∀ f ∈ functions s, Aff f := by
  intro f hf
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hf
  exact u.affine

theorem computed_endpoints (p : RegionData (n+1)) (hc : caged p) :
    Endpoints (feasible p) (functions (lower p)) (functions (upper p)) := by
  refine ⟨(Finset.insert_nonempty _ _).image _,(Finset.insert_nonempty _ _).image _,
    all_aff _,all_aff _,?_⟩
  rintro y ⟨s,hs⟩ t
  change put s y ∈ feasible p at hs
  rw [Bounds,lower_iff,upper_iff]
  constructor
  · intro ht
    have hu := hc (put t y) ht 0
    rw [put_zero,abs_le] at hu
    exact ⟨⟨hu.1,fun u h a => (test_above u y t a).mp (ht u h)⟩,
      ⟨hu.2,fun u h a => (test_below u y t a).mp (ht u h)⟩⟩
  · rintro ⟨⟨_,hl⟩,_,hr⟩ u hu
    rcases lt_trichotomy (u.coef 0) 0 with h|h|h
    · exact (test_below u y t h).mpr (hr u hu h)
    · simpa [Row.at_head,h] using hs u hu
    · exact (test_above u y t h).mpr (hl u hu h)

end
end Compute
end BasisSampling.Geometry.Exact
