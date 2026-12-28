import IntegralSize

/-! Products of a variable number of stored rational factors. -/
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

def ratPartialProduct {n : ℕ} (a : Fin n → ℚ) (j : ℕ) :=
  ∏ t : Fin n, if t.val < j then a t else 1

lemma rat_product_step {n : ℕ} (a : Fin n → ℚ) (j : ℕ) (hj : j < n) :
    ratPartialProduct a (j+1) = ratPartialProduct a j * a ⟨j,hj⟩ := by
  let k : Fin n := ⟨j,hj⟩
  have he (t : Fin n) : (if t.val < j+1 then a t else 1) =
      (if t.val < j then a t else 1) * (if t = k then a t else 1) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [ratPartialProduct,he,prod_mul_distrib]
  simp [k]

lemma rat_product_fits {n b : ℕ} (a : Fin n → ℚ) (h : ∀ i, Fits b (a i))
    (j : ℕ) : Fits (n*b) (ratPartialProduct a j) := by
  have H := product_bits univ (fun t : Fin n => if t.val < j then a t else 1)
    (b:=b) (by intro i; split; exact h i; exact Fits.one _)
  simpa only [ratPartialProduct,card_univ,Fintype.card_fin] using H

lemma Table.prodRat {a : ∀ i, Fin (f i) → ℚ}
    (h : Table O L x (fun i j => ratWord (a i j))) (hx : Sized L x)
    (hn : Unary O L x f) : Fraction O L x (fun i => ∏ j, a i j) := by
  have hs := hn.short.mul h.size
  have hh : Computes O L x (fun i => ratWord (ratPartialProduct (a i) (f i))) := by
    apply hn.forNat hx (fun i j => ratWord (ratPartialProduct (a i) j))
    · apply (Computes.constant O hx (ratWord 1)).congr
      intro i; simp [ratPartialProduct]
    · intro κ p j hj
      apply rat_short (hs.reindex p)
      intro t
      exact rat_product_fits _ (fun k => (rat_length _).mono (h.entry_length _ k)) _
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).read hw k hc).fraction
      apply ((hp.fraction.mul hv hw).word hw).congr
      intro t; rw [rat_product_step _ _ (hj t)]
  exact hh.fraction.congr (fun i => by simp [ratPartialProduct])

lemma Fraction.prod (hx : Sized L x) (hn : Unary O L x f) (a : ∀ i, Fin (f i) → ℚ)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Fraction O L x (fun i => ∏ j, a i j) := by
  apply Table.prodRat _ hx hn
  apply Table.make hx hn
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw
end
end BasisSampling.Program.Tape
