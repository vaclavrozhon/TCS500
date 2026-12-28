import WalkPlan

/-! A bookkeeping device for translating polynomial size and
clock estimates into the exact convention of the problem. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def Bounded (f : ℕ → ℕ) := ∃ a b : ℕ, ∀ L, f L ≤ a*(L+1)^b

namespace Bounded
variable {f g : ℕ → ℕ}

lemma const (c : ℕ) : Bounded (fun _ => c) :=
  ⟨c,0,by simp⟩

lemma arg : Bounded (fun L => L) :=
  ⟨1,1,by simp⟩

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun L => f L + g L) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,b+d,fun L => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((h L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((k L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun L => f L * g L) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a*c,b+d,fun L => (Nat.mul_le_mul (h L) (k L)).trans ?_⟩
  rw [pow_add]
  exact le_of_eq (by ring)

lemma pow (hf : Bounded f) (d : ℕ) : Bounded (fun L => f L ^ d) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a^d,b*d,fun L => ?_⟩
  rw [pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (h L) _

lemma majorant (hf : Bounded f) : ∃ a b, ∀ L, f L ≤ poly a b L := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a,b,fun L => (h L).trans ?_⟩
  unfold poly
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

lemma clock (a b : ℕ) : Bounded (poly a b) :=
  ⟨a+1,b+1,fun _ => le_rfl⟩

end Bounded

def walkLength (L : ℕ) :=
  2 * (4*(2*(L+2))^2 + (L+2)^3 + 1) * (65536*(2*(L+2))^3)^2

def work (L : ℕ) :=
  let D := 2*(L+2)
  (Polar.comparisonsNeeded L D + 2)*walkLength L + 2*((2*D+2)*walkLength L)

lemma walkLength_bound : Bounded walkLength := by
  have h := Bounded.arg.add (Bounded.const 2)
  have g := (Bounded.const 2).mul h
  exact ((Bounded.const 2).mul ((((Bounded.const 4).mul (g.pow 2)).add
    (h.pow 3)).add (.const 1))).mul (((Bounded.const 65536).mul (g.pow 3)).pow 2)

lemma work_bound : Bounded work := by
  have h := Bounded.arg.add (Bounded.const 1)
  have g := (Bounded.const 2).mul (Bounded.arg.add (Bounded.const 2))
  have b := (((Bounded.const 1).add (h.mul h)).add (g.mul g)).add (.const 2)
  exact (b.mul walkLength_bound).add ((Bounded.const 2).mul
    ((((Bounded.const 2).mul g).add (.const 2)).mul walkLength_bound))

end Stream
end
end BasisSampling.Program
