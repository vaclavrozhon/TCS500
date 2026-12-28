import ComputeForced

/-! A concrete chain order. Compute the n sets of forced elements
once. The secondary sorting key is the least index with the same
set, so equal classes occupy consecutive positions. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}

def label (M : Fin n → Subsets n) (i : Fin n) : ℕ :=
  let c := univ.filter (fun j => M j = M i)
  (M i).card * n + (c.min' ⟨i,by simp [c]⟩).val

def orderOf (O : Subsets n → Bool) (p : Fin n → ℚ) : Order n :=
  let a := Vector.ofFn (forced O p)
  (Tuple.sort (label (fun i => a[i.val]))).symm

lemma label_key (I : Subsets n → Prop) (p : Fin n → ℚ) :
    label (requiresSet I p) = key I p := by
  funext i
  unfold label key rep sameSet
  rfl

lemma order_eq (hn : 0 < n) (hm : matroid I) (ho : Agrees O I) (hp : Promised I p) :
    orderOf O p = chainOrder I p := by
  simp only [orderOf,Vector.getElem_ofFn,Fin.eta,forced_eq hn hm ho hp,label_key,chainOrder]

theorem order_maximal (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) : MaxChain I p (orderOf O p) := by
  rw [order_eq hn hm ho hp]
  exact maximal_order hm hp

end
end BasisSampling.Program.Minimize
