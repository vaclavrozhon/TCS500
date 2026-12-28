import ComparisonBatch

/-! Rational matrix operations supply affine tests on the input
cube once the order of its sampled coordinates has been fixed. -/
namespace BasisSampling.Geometry.Exact
namespace Spacings
noncomputable section
open MeasureTheory
variable {n : ℕ} {ι : Type} [Fintype ι]

lemma inverse_rat [DecidableEq ι] (M : Matrix ι ι ℝ) (hm : ∀ i j, RatVal (M i j)) :
    ∀ i j, RatVal (M⁻¹ i j) := by
  choose q hq using hm
  let A : Matrix ι ι ℚ := Matrix.of q
  let f := Rat.castHom ℝ
  have he : f.mapMatrix A = M := Matrix.ext fun i j => hq i j
  have hd : RatVal M.det :=
    ⟨A.det,show f A.det = M.det by rw [RingHom.map_det,he]⟩
  have ha : ∀ i j, RatVal (M.adjugate i j) := by
    intro i j
    refine ⟨A.adjugate i j,?_⟩
    change f.mapMatrix A.adjugate i j = _
    rw [RingHom.map_adjugate,he]
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact hd.inv.mul (ha i j)

lemma apply_mat (M : Matrix ι ι ℝ) (hm : ∀ i j, RatVal (M i j))
    (v : Vec n → Space ι) (hv : ∀ i, Aff (fun x => v x i)) (i : ι) :
    Aff (fun x => M.mulVec (v x) i) :=
  (Exact.row M hm i).subst v hv

lemma sum_rat (a : ℕ) (i j : Fin a) : RatVal (initialSums a i j) := by
  simp only [initialSums,Matrix.of_apply]
  split
  · exact .one
  · exact .zero

lemma fixed_order {a : ℕ} (u : Vec a) (v : Vec a)
    (h : ∀ i j, u i ≤ u j ↔ v i ≤ v j) : arrange v = v ∘ Tuple.sort u := by
  have hv : Monotone (v ∘ Tuple.sort u) :=
    fun i j hij => (h _ _).mp (Tuple.monotone_sort u hij)
  exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr hv).symm

end
end Spacings
end BasisSampling.Geometry.Exact
