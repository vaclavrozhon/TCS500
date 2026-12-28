import FactorChoices

/-! Addressing the two finite sets of heights. A row of the wrong
sign is sent to the always present wall of the box. Repeated heights
will later receive nonzero weight only at the first address. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def data (p : ArrayOf n m) : RegionData n := univ.image p
def wall (d : Fin 2) : ℚ := if d = 0 then 2 else -2
def crossing (d : Fin 2) (u : Row (n+1)) :=
  if d = 0 then u.coef 0 < 0 else 0 < u.coef 0
def endpoint (p : ArrayOf (n+1) m) (d : Fin 2) : ArrayOf n (m+1) :=
  Fin.cons (Row.scalar (wall d))
    (fun i => if crossing d (p i) then (p i).root else Row.scalar (wall d))

lemma data_iff (p : ArrayOf n m) (h : Row n) :
    h ∈ data p ↔ ∃ i, p i = h := by simp [data]

lemma data_endpoint (p : ArrayOf (n+1) m) (d : Fin 2) :
    data (endpoint p d) =
      insert (Row.scalar (wall d)) (((data p).filter (crossing d)).image Row.root) := by
  ext h
  simp only [data_iff,mem_insert,mem_image,mem_filter]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i =>
      simp only [endpoint,Fin.cons_succ]
      split
      · exact Or.inr ⟨p i,⟨⟨i,rfl⟩,by assumption⟩,rfl⟩
      · exact Or.inl rfl
  · rintro (rfl | ⟨u,⟨⟨i,rfl⟩,hi⟩,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ, by simp only [endpoint,Fin.cons_succ,if_pos hi]⟩

lemma high_set (p : ArrayOf (n+1) m) : data (endpoint p 0) = upper (data p) := by
  rw [data_endpoint]
  ext
  simp [wall,crossing,upper]

lemma low_set (p : ArrayOf (n+1) m) : data (endpoint p 1) = lower (data p) := by
  rw [data_endpoint]
  ext
  simp [wall,crossing,lower]

def earliest (p : ArrayOf n m) (i : Fin m) :=
  ∀ j, j < i → p j ≠ p i

lemma sum_first (p : ArrayOf n m) (f : Row n → ℚ) :
    (∑ i, if earliest p i then f (p i) else 0) = ∑ h ∈ data p, f h := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => p i) (fun i _ => (data_iff _ _).mpr ⟨i,rfl⟩) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((mem_filter.mp hj).2 i hij he)
    · exact hij
    · exact False.elim ((mem_filter.mp hi).2 j hij he.symm)
  · intro h hh
    let s := univ.filter (fun i => p i = h)
    have hs : s.Nonempty := by
      obtain ⟨j,rfl⟩ := (data_iff _ _).mp hh
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have e := (mem_filter.mp (s.min'_mem hs)).2
    refine ⟨s.min' hs,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
    intro j hj hq
    exact (not_le_of_gt hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _,hq.trans e⟩))

def substitute (p : ArrayOf (n+1) m) (h : Row n) : ArrayOf n m :=
  fun i => Row.restrictTo h (p i)

lemma data_substitute (p : ArrayOf (n+1) m) (h : Row n) :
    data (substitute p h) = face (data p) h := by
  rw [face,data,data,image_image]; rfl

end
end BasisSampling.Geometry.Exact.Compute
