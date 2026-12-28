import ProjectWords

/-! Elementary operations on binary strings, with the caller's
storage protected throughout. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Computes.cons (h : Computes O L x y) (i : Bool) :
    Computes O L x (fun j => i::y j) := by
  apply h.seq
  refine ⟨Short.add h.size (.const L 1),_,inferInstance,
    atom (Stream.tag i),_,Short.const L 1,?_⟩
  exact fun j v b => ⟨b,1,le_rfl,prefix_exec (O j) b _ v i⟩

lemma Computes.prepend (h : Computes O L x y) (u : Bits) :
    Computes O L x (fun j => u ++ y j) := by
  induction u with
  | nil => exact h
  | cons i u ih => exact ih.cons i

lemma Computes.constant (O : ι → Oracle) (hx : Sized L x) (u : Bits) :
    Computes O L x (fun _ => u) := by
  have he : Computes O L x (fun _ => []) := by
    refine ⟨Short.const L 0,_,inferInstance,clear,_,((Short.const L 2).mul hx).add (.const L 1),?_⟩
    exact fun i v b => ⟨b,_,le_rfl,(clear_iter (O i) b [] (x i) [] v).exec⟩
  exact (he.prepend u).congr (fun _ => List.append_nil _)

lemma safe_pop (D : Oracle) (b : Bool) (x v : Bits) :
    Exec (atom dropBit) D (work x v b) (work x.tail v b) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma Computes.tail (h : Computes O L x y) :
    Computes O L x (fun i => (y i).tail) := by
  apply h.seq
  have hs : Sized L (fun i => (y i).tail) :=
    Short.below h.size (fun i => by simp)
  exact ⟨hs,_,inferInstance,atom dropBit,_,Short.const L 1,
    fun i v b => ⟨b,_,le_rfl,safe_pop (O i) b (y i) v⟩⟩

lemma Computes.uncons {p : ι → Bool} (h : Computes O L x (fun i => p i::y i)) :
    Computes O L x y := h.tail

lemma Computes.suffix (h : Computes O L x y) (k : ℕ) :
    Computes O L x (fun i => (y i).drop k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact ih.tail.congr (fun i => by simp [List.tail_drop])
end
end BasisSampling.Program.Tape
