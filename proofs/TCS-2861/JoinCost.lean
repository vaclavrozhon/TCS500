import JoinWords

/-! The work to prepare the next word grows linearly in the number
of coordinates and the stored number of bits. This is polynomial in
the original input length plus the current precision. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def inputBound (r L : ℕ) := L + (L+1)*capacity r L
def stageBound (r a b L : ℕ) :=
  2*(2*capacity r L+1) + 2*(4*inputBound r L+4+poly a b (L+1)) + 2

lemma input_poly (r : ℕ) : Bounded (inputBound r) :=
  Bounded.arg.add ((Bounded.arg.add (.const 1)).mul (cap_bounded r))

lemma stage_poly (r a b : ℕ) : Bounded (stageBound r a b) := by
  have two := Bounded.const 2
  have t := two.mul ((two.mul (cap_bounded r)).add (.const 1))
  have p := (Bounded.const (a+1)).mul
    (((Bounded.arg.add (.const 1)).add (.const 1)).pow (b+1))
  exact (t.add (two.mul ((((Bounded.const 4).mul (input_poly r)).add (.const 4)).add p))).add (.const 2)

lemma length_saved {m k : ℕ} (y : Bits) (i : Prefix m k) :
    (saved y i).length = y.length + k*m := by
  rw [saved,List.length_append,history_length]

lemma stage_cost {r a b k t : ℕ} (y : Bits) (i : Prefix (capacity r y.length) k)
    (ht : t ≤ poly a b (y.length+k+1)) :
    let m := capacity r y.length
    2*(2*m+1) + 2*(joinTime (saved y i).length m + t) + 2 ≤ stageBound r a b (y.length+k) := by
  have hm : capacity r y.length ≤ capacity r (y.length+k) := by
    unfold capacity
    gcongr
    omega
  have hg : (saved y i).length + capacity r y.length ≤ inputBound r (y.length+k) := by
    rw [length_saved,add_assoc,←Nat.succ_mul]
    unfold inputBound
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hm)
  unfold stageBound joinTime
  dsimp only
  omega

variable {m k : ℕ} (O : Oracle)
theorem join_saved (y : Bits) (i : Prefix m k) (j : Fin (2^m)) :
    Exec joinRows O ((memory y m).read i j)
      (buffer (saved (k:=k+1) y (child i (fresh m j))) false [])
      (joinTime (saved y i).length m) := by
  rw [memory_read]
  have h := join_exec O (saved y i) (bitRow (fresh m j))
  rw [row_length] at h
  simpa only [saved,history_next,List.append_assoc] using h
end Stream
end
end BasisSampling.Program
