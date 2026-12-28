import CachedMinimum

/-! Obtain integer slacks from independence queries on single
subsets. No value oracle for the rank function is assumed. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}

def Agrees (O : Subsets n → Bool) (I : Subsets n → Prop) :=
  ∀ S, O S = true ↔ I S

def extendList (O : Subsets n → Bool) (S : Subsets n) : List (Fin n) → Subsets n
  | [] => ∅
  | i::l =>
    let A := extendList O S l
    if i ∈ S ∧ O (insert i A) = true then insert i A else A

lemma extendList_best (hm : matroid I) (ho : Agrees O I)
    (S : Subsets n) (l : List (Fin n)) (hl : l.Nodup) :
    Best I (l.toFinset ∩ S) (extendList O S l) := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil,empty_inter,extendList]
    exact best_of_max hm (empty_subset _) hm.1 (by simp)
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have h := ih hl'
    have hne : i ∉ l.toFinset ∩ S := by simp [hi]
    rw [List.toFinset_cons,extendList]
    by_cases hs : i ∈ S
    · have he : insert i l.toFinset ∩ S = insert i (l.toFinset ∩ S) := by
        ext j
        by_cases hj : j = i <;> simp [hj,hs]
      rw [he]
      split
      · rename_i hyes
        exact h.augment hm i hne ((ho _).mp hyes.2)
      · rename_i hno
        exact h.skip hm i (fun hI => hno ⟨hs,(ho _).mpr hI⟩)
    · have he : insert i l.toFinset ∩ S = l.toFinset ∩ S := by
        ext j
        by_cases hj : j = i <;> simp [hj,hs]
      simpa only [he,hs,false_and,if_false] using h

def rankQuery (O : Subsets n → Bool) (S : Subsets n) :=
  (extendList O S (List.finRange n)).card

lemma rank_eq (hm : matroid I) (ho : Agrees O I) (S : Subsets n) :
    rankQuery O S = rk I S := by
  have hh := extendList_best hm ho S (List.finRange n) (List.nodup_finRange n)
  have he : (List.finRange n).toFinset = univ := by ext; simp
  rw [he,univ_inter] at hh
  exact hh.eq.symm

def scaled (p : Fin n → ℚ) (i : Fin n) : ℤ :=
  ((Program.denom p / (p i).den : ℕ):ℤ) * (p i).num

lemma scaled_eq (p : Fin n → ℚ) (i : Fin n) :
    (scaled p i:ℝ) = (Program.denom p:ℝ) * (p i:ℝ) := by
  have hd : (0:ℝ) < (p i).den := by exact_mod_cast (p i).den_pos
  rw [scaled,Rat.cast_def,Int.cast_mul,Int.cast_natCast,Nat.cast_div (one_denom p i) hd.ne']
  ring

def slackZ (O : Subsets n → Bool) (p : Fin n → ℚ) (S : Subsets n) : ℤ :=
  (Program.denom p:ℤ)*rankQuery O S - ∑ i ∈ S, scaled p i

lemma slackZ_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (S : Subsets n) :
    (slackZ O p S:ℝ) = (Program.denom p:ℝ) * slack I p S := by
  simp [slackZ,slack,rank_eq hm ho,scaled_eq,mul_sub,mul_sum]

end
end BasisSampling.Program.Minimize
