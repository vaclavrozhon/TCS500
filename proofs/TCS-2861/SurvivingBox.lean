import PrefixSeparation

/-! A strictly better subset survives with a whole small box,
including at the boundary of the unit cube. Integer values supply
a gap of one. Half of this gap pays for the side length. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
open Walk

def Size (f : Subsets n → ℤ) (B : ℕ) := ∀ S, |(f S:ℝ)| ≤ 2^B
def scale (n B : ℕ) := n+B+2
def corner (S : Subsets n) (B : ℕ) (i : Fin n) :=
  if i ∈ S then 1-dyad (scale n B) else 0

lemma corner_inside (S : Subsets n) (B : ℕ) :
    block (corner S B) (dyad (scale n B)) ⊆ Set.Icc (0 : Fin n → ℝ) 1 := by
  intro x hx
  constructor
  · intro i
    apply le_trans _ (hx.1 i)
    simp only [corner,Pi.zero_apply]
    split
    · exact sub_nonneg.mpr (dyad_le _)
    · exact le_rfl
  · intro i
    apply le_trans (hx.2 i)
    simp only [corner,Pi.one_apply]
    split
    · linarith
    · simpa using dyad_le (scale n B)

lemma corner_close {S : Subsets n} {B : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ block (corner S B) (dyad (scale n B))) (i : Fin n) :
    |x i - Polar.mark S i| ≤ dyad (scale n B) := by
  have hl := hx.1 i
  have hu := hx.2 i
  have hp := dyad_pos (scale n B)
  by_cases h : i ∈ S <;> simp only [corner,Polar.mark,h,if_true,if_false] at hl hu ⊢ <;>
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma gradient_size {B : ℕ} (h : Size f B) (σ : Order n) (i : Fin n) :
    |vector (gradient f σ) i| ≤ 2 * 2^B := by
  rw [vector,gradient,Int.cast_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

lemma small_total (n B : ℕ) : (n:ℝ) * (2*2^B*dyad (scale n B)) ≤ 1/2 := by
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  apply (mul_le_mul_of_nonneg_right hn (by have := dyad_pos (scale n B); positivity :
    (0:ℝ) ≤ 2 * 2^B * dyad (scale n B))).trans
  rw [dyad,scale,pow_add,pow_add]
  field_simp
  norm_num

lemma spread {B : ℕ} (h : Size f B) (σ : Order n) {S : Subsets n} {x : Fin n → ℝ}
    (hx : x ∈ block (corner S B) (dyad (scale n B))) :
    vector (gradient f σ) ⬝ᵥ x ≤ vector (gradient f σ) ⬝ᵥ Polar.mark S + 1/2 := by
  rw [add_comm,←sub_le_iff_le_add,←dotProduct_sub]
  have hu (i : Fin n) : vector (gradient f σ) i * (x-Polar.mark S) i ≤
      2*2^B*dyad (scale n B) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul (gradient_size h _ _) (corner_close hx _) (abs_nonneg _) (by positivity)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he.trans (small_total n B)

end
end BasisSampling.Program.Minimize
