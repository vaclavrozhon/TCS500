import StateBits

/-! Eager evaluation of stored coordinates matters. In particular
the next normal should not recursively recompute old matrix entries.
Use a tail loop with a row table and a table of center numerators. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}

structure Stored (n : ℕ) where
  b : Vector ℤ n
  A : Vector (Vector ℤ n) n
  d : ℕ

def freeze (E : Frame n) : Stored n :=
  ⟨Vector.ofFn E.b,Vector.ofFn (fun i => Vector.ofFn (E.A i)),E.d⟩

def thaw (z : Stored n) : Frame n :=
  ⟨(fun i => z.b[i.val]),Matrix.of (fun i j => z.A[i.val][j.val]),z.d⟩

@[simp] lemma thaw_freeze (E : Frame n) : thaw (freeze E) = E := by
  simp only [thaw,freeze,Vector.getElem_ofFn,Fin.eta]
  rfl

def advance (f : Subsets n → ℤ) (z : Stored n × Subsets n) : Stored n × Subsets n :=
  let E := thaw z.1
  let a := Vector.ofFn (oracle f E)
  (freeze (E.next fun i => a[i.val]),better f z.2 (scan f (arrange E) n))

def iterate (f : Subsets n → ℤ) : ℕ → Stored n × Subsets n → Stored n × Subsets n
  | 0, z => z
  | k+1, z => iterate f k (advance f z)

def save (z : Frame n × Subsets n) := (freeze z.1,z.2)

theorem iterate_eq (f : Subsets n → ℤ) (k l : ℕ) :
    iterate f k (save (optimize f l)) = save (optimize f (l+k)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [iterate,show advance f (save (optimize f l)) = save (optimize f (l+1)) by
      simp only [advance,optimize,save,thaw_freeze,Vector.getElem_ofFn,Fin.eta],ih]
    rw [show l+1+k = l+k.succ by omega]

def minimize (f : Subsets n → ℤ) (B : ℕ) :=
  (iterate f (rounds n (scale n B)) (freeze (Frame.start n),∅)).2

theorem minimize_le (hn : 0 < n) (hf : Sub f) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    f (minimize f B) ≤ f S := by
  have hh := iterate_eq f (rounds n (scale n B)) 0
  rw [zero_add] at hh
  unfold minimize
  rw [show (freeze (Frame.start n),(∅:Subsets n)) = save (optimize f 0) from rfl,hh]
  exact minimum hn hf hB S

end
end BasisSampling.Program.Minimize
