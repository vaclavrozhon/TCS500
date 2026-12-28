import VolumeReduction

/-! A commutativity property of the rational evaluator. This allows
storing factors in fixed slots instead of growing a stack of factors
during the expansion of a product. -/
namespace BasisSampling.Geometry.Exact.Compute
noncomputable section
open Finset
open scoped Classical
variable {n m k : ℕ}

def SymmetricLeaf (f : Leaf n) :=
  ∀ (k : ℕ) {a b : Factors n}, a.Perm b → f k a = f k b

lemma symmetric_expand {f : Leaf n} (hf : SymmetricLeaf f) (a : Factors (n+1)) :
    SymmetricLeaf (expand f a) := by
  induction a with
  | nil => exact hf
  | cons u a ih =>
    intro k b c h
    rw [expand,expand,ih _ h,ih _ (h.cons u.drop)]

lemma perm_expand {f : Leaf n} (hf : SymmetricLeaf f)
    {a b : Factors (n+1)} (h : a.Perm b) (j : ℕ) (c : Factors n) :
    expand f a j c = expand f b j c := by
  induction h generalizing j c with
  | nil => rfl
  | cons u h ih =>
    rw [expand,expand,ih (j+1) c,ih j (u.drop :: c)]
  | swap x y l =>
    simp only [expand]
    rw [symmetric_expand hf l j (List.Perm.swap y.drop x.drop c)]
    ring
  | trans _ _ h1 h2 => exact (h1 j c).trans (h2 j c)

lemma compute_perm (p : RegionData n) {a b : Factors n} (h : a.Perm b) :
    compute n p a = compute n p b := by
  induction n with
  | zero =>
    rw [compute,compute,(h.map Row.bias).prod_eq]
  | succ n ih =>
    rw [compute,compute]
    refine perm_expand ?_ h _ _
    intro k c d hc
    have H (u : Row n) : atHeight (compute n) p k c u = atHeight (compute n) p k d u :=
      congrArg (· / ((k:ℚ)+1)) (ih _ (hc.append_left _))
    simp only [heights,H]

lemma expand_diff (f g : Leaf n) (a : Factors (n+1)) (j : ℕ) (c : Factors n) :
    expand (fun i l => f i l - g i l) a j c = expand f a j c - expand g a j c := by
  induction a generalizing j c with
  | nil => rfl
  | cons u a ih =>
    simp only [expand,ih]
    ring

lemma expand_sum {α : Type} (s : Finset α) (f : α → Leaf n)
    (a : Factors (n+1)) (j : ℕ) (c : Factors n) :
    expand (fun i l => ∑ x ∈ s, f x i l) a j c = ∑ x ∈ s, expand (f x) a j c := by
  induction a generalizing j c with
  | nil => rfl
  | cons u a ih => simp only [expand,ih,mul_sum,sum_add_distrib]

end
end BasisSampling.Geometry.Exact.Compute
