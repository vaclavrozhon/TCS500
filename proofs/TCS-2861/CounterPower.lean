import FirstRequest

/-! A fixed controller can allocate a polynomial number of random
coordinates without computing the dimension. The initial counter
equals the even power of the padded input length. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def capacity (k L : ℕ) := (L+2)^(2*k)
lemma cap_bounded (k : ℕ) : Bounded (capacity k) :=
  (Bounded.arg.add (.const 2)).pow _

lemma accommodates : ∃ k, ∀ L, work L ≤ capacity k L := by
  obtain ⟨a,b,h⟩ := work_bound
  refine ⟨a+b, fun L => (h L).trans ?_⟩
  have ha : a ≤ (L+2)^a :=
    (@Nat.lt_two_pow_self a).le.trans (Nat.pow_le_pow_left (by omega) _)
  refine (Nat.mul_le_mul ha (Nat.pow_le_pow_left (show L+1 ≤ L+2 by omega) b)).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

def growTime : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,L => growTime k L +
    (Rare.price (L+2) (capacity k L) + Rare.price (L+2) ((L+2)*capacity k L))

lemma grow_poly (k : ℕ) : Bounded (growTime k) := by
  induction k with
  | zero => exact Bounded.const 1
  | succ k ih =>
    have h := Bounded.arg.add (.const 2)
    have t := ((Bounded.const 4).mul h).add (.const 4)
    exact ih.add (((t.mul (cap_bounded k)).add (.const 1)).add
      ((t.mul (h.mul (cap_bounded k))).add (.const 1)))

def prime : Atomic 3 := fun _ _ _ => (![.push false,.keep,.keep,.keep],.wait)
def growState (k : ℕ) (x : Bits) :=
  four (marks (capacity k x.length)) (padded x) [] [] [] false

lemma grow_block (k : ℕ) : ∃ (Q : Type) (_ : Fintype Q) (U : Block 3 Q),
    ∀ (O : Oracle) (x : Bits), Exec U O (buffer (padded x) false []) (growState k x)
      (growTime k x.length) := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,atom prime,fun O x => ?_⟩
    apply exec_atom
    intro w
    refine store_eq ?_ rfl rfl rfl
    intro i; fin_cases i <;> rfl
  | succ k ih =>
    obtain ⟨Q,hQ,U,hU⟩ := ih
    refine ⟨_,inferInstance,seqBlock U raiseCube, fun O x => ?_⟩
    have hg := timesExec O true (capacity k x.length) (padded x)
    have hh := timesExec O false ((padded x).length*capacity k x.length) (padded x)
    have he : (padded x).length = x.length+2 := rfl
    rw [he] at hg hh
    rw [show (x.length+2)*((x.length+2)*capacity k x.length) =
      capacity (k+1) x.length by unfold capacity; rw [Nat.mul_succ,pow_add]; ring] at hh
    exact (hU O x).then_do (hg.then_do hh)
end Stream
end
end BasisSampling.Program
