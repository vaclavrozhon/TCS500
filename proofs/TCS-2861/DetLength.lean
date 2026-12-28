import BothOrders

/-! Any matrix on the tapes has entries whose binary lengths are
bounded by the stored length. This gives a uniform clock parameter
for the determinant computation even before a geometric bound is used. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Determinant
variable {M : ∀ i, Mat (f i)}

lemma table_length {n : ℕ} (a : Fin n → Bits) (j : Fin n) : (a j).length ≤ (tab a).length := by
  have he (u : Bits) (l : List Bits) (hu : u ∈ l) : u.length ≤ (rows l).length := by
    induction l with
    | nil => simp at hu
    | cons v l ih =>
      rw [rows_cons,frame_length]
      rcases List.mem_cons.mp hu with rfl|e
      · omega
      · exact (ih e).trans (Nat.le_add_left _ _)
  exact he _ _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

lemma matrixBound {n : ℕ} (A : Mat n) :
    Bounded A (2 ^ (2 * (n + (imat A).length))) := by
  intro i j
  have h := (table_length (fun k => intWord (A i k)) j).trans
    (table_length (fun k => ivec (A k)) i)
  rw [intWord,List.length_cons,bin_len] at h
  change (A i j).natAbs.log2+1+1 ≤ (imat A).length at h
  have e : (A i j).natAbs ≤ 2 ^ (2 * (n + (imat A).length)) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Int.natCast_natAbs]
  exact_mod_cast e

lemma matrix_size (hn : Short L f) (hb : Short L g)
    (hM : ∀ i, Bounded (M i) (2^(g i))) : Sized L (fun i => imat (M i)) := by
  apply tab_size (b:=fun i j => ivec (M i j)) hn
  intro κ p j
  apply tab_size (b:=fun t k => intWord (M (p t) (j t) k)) (hn.reindex p)
  intro μ q k
  apply int_size
  apply ((Small.twoPow hb).reindex (p ∘ q)).below
  intro t
  apply abs_nat_bound
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hM _ _ _

def detWord {n : ℕ} (u : ℤ × Mat n) := frame (intWord u.1) (imat u.2)

lemma det_size (hn : Short L f) (hk : Short L g) (hm : Sized L (fun i => imat (M i))) :
    Sized L (fun i => detWord (compute (M i) (g i))) := by
  have hb := ((Short.const L 4).mul (hn.add hm)).mul hk
  have h (i : ι) := record_bits (M:=M i) (by simp) (matrixBound (M i)) (g i)
  apply sized_frame
  · apply int_size
    apply (Small.twoPow hb).below
    intro i
    apply abs_nat_bound
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (h i).1
  exact matrix_size hn hb (fun i => (h i).2)
end
end BasisSampling.Program.Tape
