import VolumeBits

/-! Building the rows of an instance from smaller affine forms.
A dot product with rational coefficients changes the exponent by
at most the sum of the sizes of the individual products plus one
per summand. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

namespace Row
variable {ι : Type}
def project (i : Fin n) : Row n := ⟨0,fun j => if i = j then 1 else 0⟩
def minus (u v : Row n) := u.plus (v.times (-1))
def linear (s : Finset ι) (q : ι → ℚ) (u : ι → Row n) : Row n :=
  ⟨∑ i ∈ s, q i * (u i).bias,fun j => ∑ i ∈ s, q i * (u i).coef j⟩

@[simp] lemma val_project (i : Fin n) (x : Vec n) : (project i).val x = x i := by
  simp [val,project,apply_ite Rat.cast,ite_mul]

@[simp] lemma val_minus (u v : Row n) (x : Vec n) :
    (u.minus v).val x = u.val x - v.val x := by simp [minus,sub_eq_add_neg]

lemma val_linear (s : Finset ι) (q : ι → ℚ) (u : ι → Row n) (x : Vec n) :
    (linear s q u).val x = ∑ i ∈ s, (q i:ℝ) * (u i).val x := by
  simp only [val, linear,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ)]

lemma project_bits (i : Fin n) : (project i).Bounded 0 := by
  refine ⟨Fits.zero _,fun j => ?_⟩
  simp only [project]
  split
  · exact Fits.one _
  · exact Fits.zero _

lemma Bounded.minus {a b : ℕ} {u v : Row n} (hu : u.Bounded a) (hv : v.Bounded b) :
    (u.minus v).Bounded (a+b+1) :=
  (hu.plus (hv.times (Fits.one 0).neg)).mono (by omega)

lemma linear_bits {a b : ℕ} (s : Finset ι) (q : ι → ℚ) (u : ι → Row n)
    (hq : ∀ i ∈ s, Fits a (q i)) (hu : ∀ i ∈ s, (u i).Bounded b) :
    (linear s q u).Bounded (s.card * (a+b+1)) :=
  ⟨Fits.sum _ _ fun i hi => (hq i hi).mul (hu i hi).1,
    fun j => Fits.sum _ _ fun i hi => (hq i hi).mul ((hu i hi).2 j)⟩

end Row
end Compute
end BasisSampling.Geometry.Exact
