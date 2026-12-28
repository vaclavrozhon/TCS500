import ComputedBounds

/-! Expand a product of rows by choosing either the leading variable
or the remaining affine factor. Each leaf holds a power of the head
variable and an unexpanded product in one fewer dimension. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

abbrev Factors (n : ℕ) := List (Row n)
abbrev Leaf (n : ℕ) := ℕ → Factors n → ℚ

def expand (F : Leaf n) : Factors (n+1) → Leaf n
  | [], k, a => F k a
  | u::us, k, a =>
      u.coef 0 * expand F us (k+1) a + expand F us k (u.drop :: a)

noncomputable section
def product (a : Factors n) (x : Vec n) := (a.map fun u => u.val x).prod

@[simp] lemma product_nil (x : Vec n) : product [] x = 1 := rfl
@[simp] lemma product_cons (u : Row n) (a : Factors n) (x : Vec n) :
    product (u::a) x = u.val x * product a x := rfl

lemma product_poly (a : Factors n) : Poly (product a) := by
  induction a with
  | nil => exact .aff (.const .one)
  | cons u us ih => exact (.mul (.aff u.affine) ih)

lemma product_repeat (u : Row n) (k : ℕ) (a : Factors n) (x : Vec n) :
    product (List.replicate k u ++ a) x = u.val x ^ k * product a x := by
  simp [product]

def term (a : Factors (n+1)) (k : ℕ) (b : Factors n) (x : Vec (n+1)) :=
  product a x * powerTerm k (product b) x

lemma term_cont (a : Factors (n+1)) (k : ℕ) (b : Factors n) :
    Continuous (term a k b) :=
  (product_poly a).cont.mul (Expanded.term k (product_poly b)).cont

lemma term_decompose (u : Row (n+1)) (a : Factors (n+1)) (k : ℕ) (b : Factors n) :
    term (u::a) k b = fun x =>
      (u.coef 0:ℝ) * term a (k+1) b x + term a k (u.drop::b) x := by
  funext x
  have hx : put (x 0) (tail x) = x := by
    funext j
    cases j using Fin.cases with
    | zero => rw [put_zero]
    | succ i => rw [put_succ]; rfl
  have he := u.at_head (x 0) (tail x)
  rw [hx] at he
  simp only [term,powerTerm,product_cons,he,pow_succ]
  ring

lemma expand_exact {P : Set (Vec (n+1))} (hc : IsCompact P) {F : Leaf n}
    (h : ∀ k b, (F k b:ℝ) = ∫ x in P, powerTerm k (product b) x)
    (a : Factors (n+1)) (k : ℕ) (b : Factors n) :
    (expand F a k b:ℝ) = ∫ x in P, term a k b x := by
  induction a generalizing k b with
  | nil => simp [expand,h,term]
  | cons u a ih =>
    rw [expand, Rat.cast_add,Rat.cast_mul,term_decompose,integral_add
      (((term_cont a (k+1) b).const_mul _).continuousOn.integrableOn_compact hc)
      ((term_cont a k (u.drop::b)).continuousOn.integrableOn_compact hc),
      integral_const_mul,ih,ih]

end
end Compute
end BasisSampling.Geometry.Exact
