import ConditionProgram

/-! Sums of variable-length tables of reduced rationals. A uniform
bit bound for all entries follows from the length of the table.
Partial sums cost at most this bound plus one per summand. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}

lemma length_in_rows (u : Bits) (l : List Bits) (hu : u ∈ l) : u.length ≤ (rows l).length := by
  induction l with
  | nil => simp at hu
  | cons v l ih =>
    rw [rows_cons,frame_length]
    rcases List.mem_cons.mp hu with rfl|e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

lemma Table.entry_length {a : ∀ i, Fin (f i) → Bits}
    (_h : Table O L x a) (i : ι) (j : Fin (f i)) :
    (a i j).length ≤ (tab (a i)).length :=
  length_in_rows _ _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

lemma rat_length (q : ℚ) : Fits (ratWord q).length q := by
  rw [ratWord,frame_length,intWord,List.length_cons,bin_len,bin_len]
  constructor
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma rat_short {a : ι → ℚ} (h : Short L b) (ha : ∀ i, Fits (b i) (a i)) :
    Sized L (fun i => ratWord (a i)) :=
  rat_size ((Small.twoPow h).below (fun i => (ha i).num))
    ((Small.twoPow h).below (fun i => (ha i).den))

def ratPrefix {n : ℕ} (a : Fin n → ℚ) (j : ℕ) :=
  ∑ t : Fin n, if t.val < j then a t else 0

lemma rat_step {n : ℕ} (a : Fin n → ℚ) (j : ℕ) (hj : j < n) :
    ratPrefix a (j+1) = ratPrefix a j + a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 0) =
      (if t.val < j then a t else 0) + (if t = k then a t else 0) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [ratPrefix,he,sum_add_distrib]
  simp [k]

lemma rat_fits {n b : ℕ} (a : Fin n → ℚ) (h : ∀ i, Fits b (a i))
    (j : ℕ) : Fits (n*(b+1)) (ratPrefix a j) := by
  have H := Fits.sum univ (fun t : Fin n => if t.val < j then a t else 0)
    (b:=b) (by intro i _; split; exact h i; exact Fits.zero _)
  simpa only [ratPrefix,card_univ,Fintype.card_fin] using H

lemma Table.sumRat {a : ∀ i, Fin (f i) → ℚ}
    (h : Table O L x (fun i j => ratWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Fraction O L x (fun i => ∑ j, a i j) := by
  have hs := hn.short.mul (h.size.add (.const L 1))
  have hh : Computes O L x (fun i => ratWord (ratPrefix (a i) (f i))) := by
    apply hn.forNat hx (fun i j => ratWord (ratPrefix (a i) j))
    · apply (Computes.constant O hx (ratWord 0)).congr
      intro i; simp [ratPrefix]
    · intro κ p j hj
      apply rat_short (hs.reindex p)
      intro t
      exact rat_fits _ (fun k => (rat_length _).mono (h.entry_length _ k)) _
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).fraction
      apply ((hp.fraction.add hv hw).word hw).congr
      intro t; rw [rat_step _ _ (hj t)]
  exact hh.fraction.congr (fun i => by simp [ratPrefix])

lemma Fraction.sum (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i) → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction O L x (fun i => ∑ j, a i j) := by
  apply Table.sumRat _ hx hn
  apply Table.make hx hn
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw
end
end BasisSampling.Program.Tape
