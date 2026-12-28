import EndpointList

/-! The value of one integration level is the sum over a rectangular
array of choices. It is harmless for rows or heights to coincide. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def integralValue (p : ArrayOf n m) (a : ArrayOf n k) :=
  compute n (data p) (List.ofFn a)

def factorRate (a : ArrayOf (n+1) k) (t : Flags k) := leading a t / ((selected t:ℚ) + 1)
def leafValue (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (h : Row n) :=
  ∑ t : Flags k, factorRate a t * integralValue (substitute p h) (nextFactors a t h)

lemma leaf_value (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (h : Row n) :
    leafValue p a h =
      expand (fun i l => atHeight (compute n) (data p) i l h) (List.ofFn a) 0 [] := by
  rw [← all_flags]
  refine sum_congr rfl ?_
  intro t _
  simp [factorRate,integralValue,nextFactors,data_substitute,contribution]
  ring

def multiplier (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (d : Fin 2)
    (i : Fin (m+1)) (t : Flags k) :=
  if earliest (endpoint p d) i then (if d = 0 then factorRate a t else -factorRate a t) else 0

def nextValue (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (d : Fin 2)
    (i : Fin (m+1)) (t : Flags k) :=
  integralValue (substitute p (endpoint p d i)) (nextFactors a t (endpoint p d i))

lemma one_side (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) (d : Fin 2) :
    (∑ i, ∑ t, multiplier p a d i t * nextValue p a d i t) =
       if d = 0 then ∑ h ∈ data (endpoint p d), leafValue p a h
       else -(∑ h ∈ data (endpoint p d), leafValue p a h) := by
  rw [← sum_first]
  by_cases hd : d = 0
  · rw [if_pos hd]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : earliest (endpoint p d) i <;>
      simp only [multiplier,if_pos hd,h,if_false,if_true,zero_mul,sum_const_zero,nextValue,leafValue]
  · rw [if_neg hd,←sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : earliest (endpoint p d) i <;>
      simp only [multiplier,if_neg hd,h,if_false,if_true,zero_mul,sum_const_zero,neg_zero,neg_mul,
        sum_neg_distrib,nextValue,leafValue]

theorem integral_step (p : ArrayOf (n+1) m) (a : ArrayOf (n+1) k) :
    integralValue p a = ∑ d, ∑ i, ∑ t, multiplier p a d i t * nextValue p a d i t := by
  rw [Fin.sum_univ_two,one_side,one_side,if_pos rfl,if_neg one_ne_zero,high_set,low_set,
    ← sub_eq_add_neg,integralValue,compute]
  unfold heights
  rw [expand_diff]
  rw [expand_sum _ (fun h k b => atHeight (compute n) (data p) k b h),
    expand_sum _ (fun h k b => atHeight (compute n) (data p) k b h)]
  simp only [leaf_value]

end
end BasisSampling.Geometry.Exact.Compute
