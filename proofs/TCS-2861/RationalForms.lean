import GeometricWalk

/-! Rational scalars, affine functions, and polynomials. These
predicates live on the same real-valued functions as the volume
argument, so no change of the ambient measure is involved. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

def RatVal (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

namespace RatVal
variable {x y : ℝ}
lemma nat (n : ℕ) : RatVal n := ⟨n,by simp⟩
lemma zero : RatVal 0 := ⟨0,by simp⟩
lemma one : RatVal 1 := ⟨1,by simp⟩
lemma add (hx : RatVal x) (hy : RatVal y) : RatVal (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩
lemma neg (hx : RatVal x) : RatVal (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,by simp⟩
lemma sub (hx : RatVal x) (hy : RatVal y) : RatVal (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma mul (hx : RatVal x) (hy : RatVal y) : RatVal (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩
lemma inv (hx : RatVal x) : RatVal x⁻¹ := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a⁻¹,by simp⟩
lemma div (hx : RatVal x) (hy : RatVal y) : RatVal (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv
lemma pow (hx : RatVal x) (n : ℕ) : RatVal (x^n) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^n,by simp⟩
lemma sum (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, RatVal (f i)) :
    RatVal (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
lemma prod (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, RatVal (f i)) :
    RatVal (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
end RatVal

abbrev Form (ι : Type) := Space ι → ℝ

inductive Aff : Form ι → Prop where
  | const {c : ℝ} (hc : RatVal c) : Aff (fun _ => c)
  | proj (i : ι) : Aff (fun x => x i)
  | add {f g : Form ι} (hf : Aff f) (hg : Aff g) : Aff (fun x => f x + g x)
  | mul {c : ℝ} {f : Form ι} (hc : RatVal c) (hf : Aff f) : Aff (fun x => c * f x)

inductive Poly : Form ι → Prop where
  | aff {f : Form ι} (hf : Aff f) : Poly f
  | add {f g : Form ι} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x)
  | mul {f g : Form ι} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x)

variable {f g : Form ι}
lemma Aff.cont (hf : Aff f) : Continuous f := by
  induction hf with
  | const _ => exact continuous_const
  | proj i => exact continuous_apply _
  | add _ _ h k => exact h.add k
  | mul _ _ h => exact continuous_const.mul h

lemma Aff.value (hf : Aff f) {x : Space ι} (hx : ∀ i, RatVal (x i)) : RatVal (f x) := by
  induction hf with
  | const h => exact h
  | proj i => exact hx i
  | add _ _ h k => exact h.add k
  | mul c _ h => exact c.mul h

lemma Aff.sub (hf : Aff f) (hg : Aff g) : Aff (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (Aff.mul RatVal.one.neg hg)

lemma Aff.subst (hf : Aff f) (v : Space κ → Space ι) (hv : ∀ i, Aff (fun y => v y i)) :
    Aff (fun y => f (v y)) := by
  induction hf with
  | const c => exact .const c
  | proj i => exact hv i
  | add _ _ h k => exact h.add k
  | mul c _ h => exact .mul c h

lemma Poly.cont (hf : Poly f) : Continuous f := by
  induction hf with
  | aff h => exact h.cont
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Poly.value (hf : Poly f) {x : Space ι} (hx : ∀ i, RatVal (x i)) : RatVal (f x) := by
  induction hf with
  | aff h => exact h.value hx
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Poly.pow (hf : Poly f) (n : ℕ) : Poly (fun x => (f x)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .aff (.const RatVal.one)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Exact
end
end BasisSampling.Geometry
