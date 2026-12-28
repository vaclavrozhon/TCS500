import ShortIntervals

/-! Count unresolved tests over the entire finite grid. Swapping
one digit with a free auxiliary digit counts each grid vector b times.
This avoids any hypothesis about the distribution conditional on
having reached a particular test. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

def exchange (j : Fin n) (p : Grid n b × Fin b) :=
  (Function.update p.1 j p.2, p.1 j)

lemma involutive (j : Fin n) : Function.Involutive (exchange (b:=b) j) := by
  intro p
  simp [exchange]

def bad (u : Row n) (b : ℕ) :=
  Finset.univ.filter (fun i : Grid n b => ambiguous u i)

lemma count_axis (s : Finset (Grid n b)) (j : Fin n) :
    s.card*b = ∑ i : Grid n b, (Finset.univ.filter
      (fun r : Fin b => Function.update i j r ∈ s)).card := by
  let f := fun p : Grid n b × Fin b => if p.1 ∈ s then (1:ℕ) else 0
  let e := (involutive (b:=b) j).toPerm
  calc
    _ = ∑ p, f p := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have h : (∑ i : Grid n b, if i ∈ s then (1:ℕ) else 0) = s.card := by
        rw [←Finset.sum_filter]
        simp
      change s.card*b = ∑ _ : Fin b, ∑ i : Grid n b, if i ∈ s then (1:ℕ) else 0
      simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]
    _ = ∑ p, f (e p) := (Equiv.sum_comp e f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ r : Fin b, if Function.update i j r ∈ s then (1:ℕ) else 0) = _
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem bad_bound (u : Row n) (b : ℕ) :
    (bad u b).card * b ≤ Fintype.card (Grid n b)*(2*n+1) := by
  by_cases hu : 0 < variation u
  · obtain ⟨j,hj,h⟩ := choose_axis u hu
    rw [count_axis _ j]
    calc
      _ ≤ ∑ _ : Grid n b, (2*n+1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [bad] using section_bound u i j hj h
      _ = _ := by simp
  · simp [bad,ambiguous,hu]

def unresolved (s : RegionData n) (b : ℕ) := s.biUnion fun u => bad u b

lemma unresolved_iff (s : RegionData n) (i : Grid n b) :
    i ∈ unresolved s b ↔ ∃ u ∈ s, test u i = none := by
  simp [unresolved,bad,test]

theorem union_bound (s : RegionData n) (b : ℕ) :
    (unresolved s b).card * b ≤ Fintype.card (Grid n b)*(s.card*(2*n+1)) := by
  calc
    _ ≤ (∑ u ∈ s, (bad u b).card) * b := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ u ∈ s, (bad u b).card * b := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ s, Fintype.card (Grid n b)*(2*n+1) :=
      Finset.sum_le_sum fun u _ => bad_bound u b
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_left_comm]

end Binary
end BasisSampling.Geometry.Exact
