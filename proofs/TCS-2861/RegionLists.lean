import VolumeProgram

/-! From the indexed descriptions used for the walk to lists of
inequalities. Concatenation of lists represents intersection of
regions, including coincident and redundant constraints. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma deck_rows {m n : ℕ} (a : ArrayOf n m) :
    deckWord a = rows ((List.ofFn a).map formWord) := by
  exact congrArg rows (List.ofFn_comp' a formWord)

lemma data_append {m n k : ℕ} (a : ArrayOf n m) (b : ArrayOf n k) :
    data (Fin.append a b) = data a ∪ data b := by
  ext u
  simp only [data_iff,mem_union,← List.mem_ofFn,List.ofFn_fin_append,List.mem_append]

lemma data_cons {m n : ℕ} (u : Row n) (a : ArrayOf n m) :
    data (Fin.cons u a) = insert u (data a) := by
  ext v
  simp only [data_iff,mem_insert,← List.mem_ofFn,List.ofFn_cons,List.mem_cons]

lemma Deck.append {a : ∀ i, ArrayOf (n i) (m i)} {b : ∀ i, ArrayOf (n i) (k i)}
    (u : Deck O L x a) (v : Deck O L x b) (hx : Sized L x) :
    Deck O L x (fun i => Fin.append (a i) (b i)) := by
  have hw (u v w : Bits) : frame u (v ++ w) = frame u v ++ w := by
    induction u with
    | nil => rfl
    | cons b u ih => simp only [frame,ih,List.cons_append]
  have H (l r : List Bits) : rows (l++r) = rows l ++ rows r := by
    induction l with
    | nil => rfl
    | cons h l ih =>
      rw [List.cons_append,rows_cons,ih,rows_cons]
      exact hw _ _ _
  have hv : Computes O L x (fun i => deckWord (a i) ++ deckWord (b i)) :=
    Computes.append u v hx
  apply hv.congr
  intro i
  change _ = deckWord _
  rw [deck_rows,deck_rows,deck_rows,List.ofFn_fin_append,List.map_append,H]

def axisRows (s : Instance) {d : ℕ} (a : s.AxisIndex → Row d) : ArrayOf d s.dim :=
  fun i => a (s.layout.symm i)

lemma axis_data (s : Instance) {d : ℕ} (a : s.AxisIndex → Row d) :
    data (axisRows s a) = univ.image a := by
  ext u
  rw [data_iff,mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,mem_univ _,rfl⟩
  · rintro ⟨i,_,rfl⟩
    exact ⟨s.layout i,by simp [axisRows]⟩

lemma Computes.axisDeck (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hx : Sized L x) (hn : Unary (fun i => (s i).oracle) L x n)
    (a : ∀ i, (s i).AxisIndex → Row (n i))
    (read : AxisForms (s:=s) (fun i => (s i).oracle) L x a) :
    Deck (fun i => (s i).oracle) L x (fun i => axisRows (s i) (a i)) := by
  apply Deck.make hx hn (h.dimensionOf hx)
  intro κ p j w hw hi hc
  exact read p _ hw hi ((hi.seq (h.reindex p)).axisLength hw j hc)

end
end BasisSampling.Program.Tape
