import ExplicitRule

/-! Renaming a coordinate does not change the grid comparison
provided distinct coordinates stay distinct. The score just reads
the selected digits and the sum of absolute coefficients is unchanged. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {a b k n : ℕ} {α β : Type}

lemma renamed_bias (e : Fin a → Fin n) (u : Row a) :
    (renameRow e u).bias = u.bias := by
  simp [renameRow,Row.plus,Row.scalar,Row.linear,Row.project]

lemma renamed_coef (e : Fin a → Fin n) (u : Row a) (i : Fin n) :
    (renameRow e u).coef i = ∑ j, if e j = i then u.coef j else 0 := by
  simp [renameRow,Row.plus,Row.scalar,Row.linear,Row.project,mul_ite]

lemma renamed_score (e : Fin a → Fin n) (u : Row a) (x : Grid n b) :
    score (renameRow e u) x = score u (x ∘ e) := by
  simp only [score,renamed_bias,renamed_coef,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma renamed_abs {e : Fin a → Fin n} (he : Function.Injective e)
    (u : Row a) (i : Fin n) :
    |(renameRow e u).coef i| = ∑ j, if e j = i then |u.coef j| else 0 := by
  rw [renamed_coef]
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    simp [he.eq_iff]
  · push Not at hi
    simp [hi]

lemma renamed_variation {e : Fin a → Fin n} (he : Function.Injective e)
    (u : Row a) : variation (renameRow e u) = variation u := by
  simp only [variation,renamed_abs he]
  rw [sum_comm]
  simp

lemma renamed_test {e : Fin a → Fin n} (he : Function.Injective e)
    (u : Row a) (x : Grid n b) : test (renameRow e u) x = test u (x ∘ e) := by
  simp only [test,ambiguous,renamed_score,renamed_variation he]

lemma lift_test (u : Row n) (x : Grid (n+1) b) :
    test (liftRow u) x = test u (x ∘ Fin.succ) := by
  have hs : score (liftRow u) x = score u (x ∘ Fin.succ) := by
    rw [score,Fin.sum_univ_succ]
    simp [score,liftRow]
  have hv : variation (liftRow u) = variation u := by
    rw [variation,Fin.sum_univ_succ]
    simp [variation,liftRow]
  simp only [test,ambiguous,hs,hv]

end BasisSampling.Geometry.Exact.Binary.Plan
