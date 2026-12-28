import FractionProgram

/-! A sequence of words is stored as a succession of framed
fields. A field may be empty. No delimiter is needed at the end. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def rows (l : List Bits) : Bits := l.foldr frame []
lemma rows_nil : rows [] = [] := rfl
lemma rows_cons (u : Bits) (l : List Bits) : rows (u::l) = frame u (rows l) := rfl

lemma rows_length (l : List Bits) (m : ℕ) (h : ∀ u ∈ l, u.length ≤ m) :
    (rows l).length ≤ l.length * (2*m+1) := by
  induction l with
  | nil => simp [rows_nil]
  | cons u l ih =>
    rw [rows_cons,frame_length,List.length_cons,Nat.succ_mul l.length]
    have hu := h u List.mem_cons_self
    have hl := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    omega

lemma rows_drop (l : List Bits) (j : ℕ) :
    (rows (l.drop j)).length ≤ (rows l).length := by
  induction l generalizing j with
  | nil => simp
  | cons u l ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons,rows_cons,frame_length]
      exact (ih j).trans (Nat.le_add_left _ _)

lemma rows_open (l : List Bits) (j : ℕ) (hj : j < l.length) :
    rows (l.drop j) = frame l[j] (rows (l.drop (j+1))) := by
  rw [List.drop_eq_getElem_cons hj,rows_cons]

def lastRows (l : List Bits) (j : ℕ) := rows (l.drop (l.length-j))

lemma lastRows_next (l : List Bits) (j : ℕ) (hj : j < l.length) :
    lastRows l (j+1) =
      frame (l[l.length-(j+1)]'(by omega)) (lastRows l j) := by
  unfold lastRows
  rw [rows_open l _ (by omega),show l.length-(j+1)+1=l.length-j by omega]

lemma bounded_rows {l : ι → List Bits} (hn : Short L (fun i => (l i).length))
    (h : Sized (fun t : Σ i, Fin (l i).length => L t.1)
      (fun t => (l t.1)[t.2.val])) : Sized L (fun i => rows (l i)) := by
  obtain ⟨a,b,t⟩ := h
  have hh := (Short.const L a).mul (((Short.arg L).add (.const L 1)).pow b)
  apply (hn.mul (((Short.const L 2).mul hh).add (.const L 1))).below
  intro i
  apply rows_length
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
  exact t ⟨i,⟨j,hj⟩⟩

end
end BasisSampling.Program.Tape
