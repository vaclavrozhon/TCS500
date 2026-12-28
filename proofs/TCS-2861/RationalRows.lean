import CanonicalCounts

/-! Executable rational arithmetic for the vertical integration algorithm.
A row stores the constant and the coefficients of a single inequality.
The same representation serves for factors of a polynomial. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

structure Row (n : ℕ) where
  bias : ℚ
  coef : Fin n → ℚ
deriving DecidableEq

namespace Row
def scalar (c : ℚ) : Row n := ⟨c,fun _ => 0⟩
def plus (u v : Row n) : Row n := ⟨u.bias + v.bias,fun i => u.coef i + v.coef i⟩
def times (q : ℚ) (u : Row n) : Row n := ⟨q*u.bias,fun i => q*u.coef i⟩
def drop (u : Row (n+1)) : Row n := ⟨u.bias,fun i => u.coef i.succ⟩
def root (u : Row (n+1)) : Row n := u.drop.times (-(u.coef 0)⁻¹)
def restrictTo (h : Row n) (u : Row (n+1)) : Row n := u.drop.plus (h.times (u.coef 0))

noncomputable def val (u : Row n) (x : Vec n) : ℝ :=
  u.bias + ∑ i, (u.coef i:ℝ) * x i

lemma affine (u : Row n) : Aff u.val := by
  refine .add (.const ⟨u.bias,rfl⟩) ?_
  apply Aff.sum
  intro i _
  exact .mul ⟨u.coef i,rfl⟩ (.proj _)

@[simp] lemma val_scalar (c : ℚ) (y : Vec n) : (scalar c).val y = (c:ℝ) := by
  simp [val,scalar]

@[simp] lemma val_plus (u v : Row n) (y : Vec n) :
    (u.plus v).val y = u.val y + v.val y := by
  simp [val,plus,add_mul,Finset.sum_add_distrib]
  ring

@[simp] lemma val_times (q : ℚ) (u : Row n) (y : Vec n) :
    (u.times q).val y = (q:ℝ)*u.val y := by
  simp [val,times,mul_add,Finset.mul_sum,mul_assoc]

lemma at_head (u : Row (n+1)) (t : ℝ) (y : Vec n) :
    u.val (put t y) = (u.coef 0:ℝ)*t + u.drop.val y := by
  simp only [val,Fin.sum_univ_succ,put_zero,put_succ,drop]
  ring

@[simp] lemma val_restrict (u : Row (n+1)) (h : Row n) (y : Vec n) :
    (restrictTo h u).val y = u.val (put (h.val y) y) := by
  rw [restrictTo,val_plus,val_times,at_head,add_comm]

lemma val_injective : Function.Injective (@val n) := by
  intro u v he
  have hb : u.bias = v.bias := by
    have h := congrFun he 0
    simpa [val] using h
  have hw : u.coef = v.coef := by
    funext j
    have h := congrFun he (fun i => if i = j then 1 else 0)
    simpa [val,mul_ite,hb] using h
  cases u
  cases v
  congr

end Row
end Compute
end BasisSampling.Geometry.Exact
