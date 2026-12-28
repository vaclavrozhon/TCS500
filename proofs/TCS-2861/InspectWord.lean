import QueryWord

/-! Inspect a leading symbol, including the empty-word case.
Branching on a computed bit also allows a data-dependent push. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def inspect (f : Option Bool → Bool) : Guard 3 := fun x _ _ => f (x 1)
def bitOut (b : Bool) := seqBlock clear (atom (Stream.tag b))
def testHead (f : Option Bool → Bool) := branch (inspect f) (bitOut true) (bitOut false)

lemma bit_out (D : Oracle) (x v : Bits) (b c : Bool) :
    Exec (bitOut c) D (work x v b) (work [c] v b) (2*x.length+2) :=
  (clear_iter D b [] x [] v).exec.then_do (prefix_exec D b [] v c)

lemma test_head (D : Oracle) (x v : Bits) (b : Bool) (f : Option Bool → Bool) :
    Exec (testHead f) D (work x v b) (work [f x.head?] v b) (2*x.length+3) := by
  cases h : f x.head? with
  | false => exact exec_branch_right (fun _ => h) (bit_out D x v b false)
  | true => exact exec_branch_left (fun _ => h) (bit_out D x v b true)

lemma Computes.test (h : Computes O L x y) (f : Option Bool → Bool) :
    Computes O L x (fun i => [f (y i).head?]) :=
  h.seq ⟨Short.const L 1,_,inferInstance,testHead f,_,
    ((Short.const L 2).mul h.size).add (.const L 3),
    fun i v b => ⟨b,_,le_rfl,test_head (O i) (y i) v b f⟩⟩

lemma Computes.head {p : ι → Bool} (h : Computes O L x (fun i => p i::y i)) :
    Computes O L x (fun i => [p i]) :=
  h.test (fun b => b.getD false)

lemma Computes.nonempty (h : Computes O L x y) :
    Computes O L x (fun i => [!(y i).isEmpty]) := by
  apply (h.test Option.isSome).congr
  intro i
  cases y i <;> rfl

lemma Computes.restrict (h : Computes O L x y) (p : ι → Prop) :
    Restricted O L x y p := h.reindex Subtype.val

lemma Computes.choose {p : ι → Bool} (h : Computes O L x (fun i => [p i]))
    (hx : Sized L x) (ht : Computes O L x y) (hf : Computes O L x z) :
    Computes O L x (fun i => if p i then y i else z i) := by
  apply h.casesOnBit hx
  · apply (ht.reindex Subtype.val).congr
    intro i
    exact (if_pos i.property).symm
  · apply (hf.reindex Subtype.val).congr
    intro i
    exact (if_neg (by simp [i.property])).symm

lemma Computes.push {p : ι → Bool} (h : Computes O L x (fun i => [p i]))
    (hx : Sized L x) (hy : Computes O L x y) :
    Computes O L x (fun i => p i :: y i) := by
  apply (h.choose hx (hy.cons true) (hy.cons false)).congr
  intro i
  cases p i <;> rfl
end
end BasisSampling.Program.Tape
