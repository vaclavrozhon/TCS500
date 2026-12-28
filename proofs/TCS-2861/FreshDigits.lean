import ThreePrograms

/-! Identify the exact bit order on the tape after the uniform
generator has finished its pass. The first stack symbol is the
least significant digit. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def fresh (m : ℕ) : Digits m := finFunctionFinEquiv.symm
def unpackBit (v : Fin 2) : Bool := decide (v.val = 1)
def bitRow {m : ℕ} (u : Grid m 2) := List.ofFn (fun j => unpackBit (u j))

lemma row_length {m : ℕ} (u : Grid m 2) : (bitRow u).length = m := List.length_ofFn

lemma word_of_row {m : ℕ} (u : Grid m 2) (x : Bits) :
    word m (finFunctionFinEquiv u).val x = bitRow u ++ x := by
  induction m generalizing x with
  | zero => simp [word,bitRow]
  | succ m ih =>
    let v : Grid m 2 := fun i => u i.castSucc
    have hu : (finFunctionFinEquiv u).val =
        (finFunctionFinEquiv v).val + (u (Fin.last m)).val * 2^m := by
      rw [finFunctionFinEquiv_apply,Fin.sum_univ_castSucc,finFunctionFinEquiv_apply]
      rfl
    have hb : bitRow u = bitRow v ++ [unpackBit (u (Fin.last m))] := by
      rw [bitRow,List.ofFn_succ',List.concat_eq_append]
      rfl
    rw [hb,List.append_assoc,List.singleton_append,←ih,hu,word]
    have hv := (finFunctionFinEquiv v).isLt
    have hh := (u (Fin.last m)).isLt
    rcases show (u (Fin.last m)).val = 0 ∨ (u (Fin.last m)).val = 1 by omega with hz|ho
    · simp only [unpackBit,hz,zero_mul,add_zero,if_pos hv]
      rfl
    · simp [ho,unpackBit]

theorem fresh_word {m : ℕ} (i : Fin (2^m)) :
    word m i.val [] = bitRow (fresh m i) := by
  simpa only [fresh,Equiv.apply_symm_apply,List.append_nil] using word_of_row (fresh m i) []
end Stream
end
end BasisSampling.Program
