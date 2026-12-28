import FactorOrder

/-! A choice of the head variable in each factor gives one summand
of a definite integral. A chosen head contributes its coefficient
and a copy of the endpoint. The antiderivative adds one extra copy. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

abbrev Flags (k : ℕ) := Fin k → Fin 2
abbrev ArrayOf (n k : ℕ) := Fin k → Row n

def selected (t : Flags k) : ℕ := ∑ i, if t i = 0 then 1 else 0
def leading (a : ArrayOf (n+1) k) (t : Flags k) :=
  ∏ i, if t i = 0 then (a i).coef 0 else 1
def remaining (a : ArrayOf (n+1) k) (t : Flags k) (h : Row n) : ArrayOf n k :=
  fun i => if t i = 0 then h else (a i).drop
def nextFactors (a : ArrayOf (n+1) k) (t : Flags k) (h : Row n) : ArrayOf n (k+1) :=
  Fin.cons h (remaining a t h)

def contribution (p : RegionData (n+1)) (h : Row n) (a : ArrayOf (n+1) k) (t : Flags k)
    (j : ℕ) (b : Factors n) :=
  leading a t * (compute n (face p h)
    (List.replicate (j+1) h ++ (List.ofFn (remaining a t h) ++ b)) /
    (((j + selected t : ℕ) : ℚ)+1))

lemma contribution_head (p : RegionData (n+1)) (h : Row n) (a : ArrayOf (n+1) (k+1))
    (t : Flags k) (d : Fin 2) (j : ℕ) (b : Factors n) :
    contribution p h a (Fin.cons d t) j b =
      if d = 0 then (a 0).coef 0 * contribution p h (fun i => a i.succ) t (j+1) b
      else contribution p h (fun i => a i.succ) t j ((a 0).drop :: b) := by
  let c := List.ofFn (remaining (fun i : Fin k => a i.succ) t h)
  have he : List.ofFn (remaining a (Fin.cons d t) h) =
      (if d = 0 then h else (a 0).drop) :: c := by
    rw [List.ofFn_succ]
    simp [remaining,c]
    rfl
  unfold contribution
  rw [he,List.cons_append]
  have hw : leading a (Fin.cons d t) =
      (if d = 0 then (a 0).coef 0 else 1) * leading (fun i => a i.succ) t := by
    unfold leading; rw [Fin.prod_univ_succ]; simp
  have hc : selected (Fin.cons d t) = (if d = 0 then 1 else 0) + selected t := by
    unfold selected; rw [Fin.sum_univ_succ]; simp
  rw [hw,hc]
  by_cases hd : d = 0
  · rw [if_pos hd,if_pos hd,if_pos hd,if_pos hd,← Nat.add_assoc,mul_assoc]
    rw [compute_perm (face p h) (List.perm_middle (a:=h) (l₁:=List.replicate (j+1) h)
      (l₂:=c ++ b)), List.replicate_succ (n:=j+1)]
    rfl
  · rw [if_neg hd,if_neg hd,if_neg hd,if_neg hd,one_mul,zero_add]
    rw [compute_perm (face p h) (List.Perm.append_left (List.replicate (j+1) h)
      (List.perm_middle (a:=(a 0).drop) (l₁:=c) (l₂:=b)).symm)]

lemma all_flags (p : RegionData (n+1)) (h : Row n) (a : ArrayOf (n+1) k)
    (j : ℕ) (b : Factors n) :
    (∑ t, contribution p h a t j b) =
      expand (fun i l => atHeight (compute n) p i l h) (List.ofFn a) j b := by
  induction k generalizing j b with
  | zero =>
    simp [contribution,leading,selected,expand,atHeight]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)),
      Fintype.sum_prod_type,Fin.sum_univ_two,List.ofFn_succ,expand]
    simp only [show ∀ x : Fin 2 × Flags k, (Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)) x =
        Fin.cons x.1 x.2 from fun _ => rfl,contribution_head, if_pos,one_ne_zero,if_false,
      ← mul_sum,ih]

end
end BasisSampling.Geometry.Exact.Compute
