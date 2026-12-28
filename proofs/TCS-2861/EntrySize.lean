import ExplicitMatrix

/-! The denominator of a whole transition matrix can be bounded
without computing a least common multiple. We track the product of
the reduced denominators, exactly the convention of the decoder. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

lemma Fits.pow {b : ℕ} {x : ℚ} (h : Fits b x) (t : ℕ) :
    Fits (t*b) (x^t) := by
  induction t with
  | zero => rw [pow_zero]; exact Fits.one _
  | succ t ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

lemma cubeQ_size (m k : ℕ) : Fits (k*(1+(8+2*m))) (cubeQ m k) :=
  (Fits.two.mul (width_size m)).pow k

variable {α : Type} [Fintype α] {d : ℕ}

def divisorBits (m k b : ℕ) := (1+b) + k*(1+(8+2*m))
def entryBits (m k s b h : ℕ) :=
  let Z := divisorBits m k b
  let w := h+h+1
  (w+Z) + (0+(s*(w+1)+Z)+1) + 1

theorem entry_bound [DecidableEq α] (m : ℕ) (T : α → RegionData n)
    (U : α → α → RegionData d) {b h : ℕ}
    (ht : ∀ i, Fits b (volumeOf (T i))) (hu : ∀ i j, Fits h (volumeOf (U i j)))
    (i j : α) :
    Fits (entryBits m n (Fintype.card α) b h) (matrixEntry m T U i j) := by
  have hw (k : α) := (hu i k).add (hu k i)
  have hz := (Fits.two.mul (ht i)).mul (cubeQ_size m n)
  have hs := Fits.sum Finset.univ _ (fun k _ => hw k)
  rw [Finset.card_univ] at hs
  unfold matrixEntry
  dsimp only
  apply ((hw j).div hz).add
  split
  · exact (Fits.one 0).sub (hs.div hz)
  · exact Fits.zero _

theorem den_bound (f : α → α → ℚ) {b : ℕ} (h : ∀ i j, Fits b (f i j)) :
    matrixDen f ≤ 2^(b*(Fintype.card α*Fintype.card α)) := by
  calc
    _ ≤ ∏ _ : α × α, 2^b := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun z _ => (h z.1 z.2).den)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod,←pow_mul]

theorem num_bound (f : α → α → ℚ) {b : ℕ} (h : ∀ i j, Fits b (f i j)) (i j : α) :
    matrixNum f i j ≤ 2^(b+b*(Fintype.card α*Fintype.card α)) := by
  rw [matrixNum,pow_add]
  have hw : (f i j).num.toNat ≤ (f i j).num.natAbs := by omega
  exact Nat.mul_le_mul (hw.trans (h i j).num) ((Nat.div_le_self _ _).trans (den_bound _ h))
end Compute
end BasisSampling.Geometry.Exact
