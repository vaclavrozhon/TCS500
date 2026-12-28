import IntegerEllipsoid

/-! A strict separating inequality at the current center keeps
every point on the desired side and shrinks the determinant.
The algorithm need not test strict separation or invert a matrix. -/
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
namespace Frame
variable {E : Frame n} {a : Fin n → ℤ} {x : Fin n → ℝ}

lemma start_basis (n : ℕ) : (start n).basis = (n:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [basis,start,Nat.cast_one,inv_one,one_smul]
  ext i j
  change ((((n:ℤ) • (1 : Mat n)) i j : ℤ):ℝ) = _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp

lemma start_det (n : ℕ) : (start n).basis.det = (n:ℝ)^n := by
  rw [start_basis,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]

lemma start_covers (hn : 0 < n) (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    x ∈ (start n).region := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd : x ⬝ᵥ x ≤ (n:ℝ) := by
    have hh (i : Fin n) : x i * x i ≤ 1 := by
      have hl : 0 ≤ x i := hx.1 i
      have hh : x i ≤ 1 := hx.2 i
      nlinarith
    simpa [dotProduct] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  refine ⟨(n:ℝ)⁻¹ • x,?_,?_⟩
  · change _ ⬝ᵥ _ ≤ (1:ℝ)
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←pow_two,
      inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    nlinarith
  · rw [point,start_basis,Matrix.smul_mulVec,Matrix.one_mulVec,smul_inv_smul₀ hp.ne']
    have h : (start n).center = 0 := by ext; simp [start,center,vector]
    rw [h,zero_add]

lemma strict (h : vector a ⬝ᵥ E.point z < vector a ⬝ᵥ E.center) :
    vector (E.normal a) ⬝ᵥ z < 0 := by
  have he : Matrix.vecMul (vector a) (realMat E.A) = vector (E.normal a) :=
    (funext ((Int.castRingHom ℝ).map_vecMul E.A a)).symm
  rw [point,dotProduct_add,add_lt_iff_neg_left,basis,Matrix.dotProduct_mulVec,
    Matrix.vecMul_smul,he,smul_dotProduct,smul_eq_mul] at h
  exact lt_of_not_ge fun hn => (not_lt.mpr (mul_nonneg (by positivity) hn)) h

lemma keep (hn : 0 < n) (hx : x ∈ E.region)
    (h : vector a ⬝ᵥ x < vector a ⬝ᵥ E.center) :
    x ∈ (E.next a).region ∧ E.normal a ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hs := strict h
  have hw : E.normal a ≠ 0 := by
    intro he
    rw [he,show vector (0 : Fin n → ℤ) = 0 by ext; simp [vector],zero_dotProduct] at hs
    exact (lt_irrefl _) hs
  obtain ⟨y,hy,hu⟩ := rounded_cut hn hw hz hs.le
  refine ⟨⟨y,hy,?_⟩,hw⟩
  rw [point,center_next hn,basis_next hn,←Matrix.mulVec_mulVec,hu,Matrix.mulVec_add,point]
  abel

theorem smaller (hn : 0 < n) (hd : 0 < E.basis.det) (hw : E.normal a ≠ 0) :
    0 < (E.next a).basis.det ∧
      (E.next a).basis.det ≤ E.basis.det * (1 - 1/(rate n : ℝ)) := by
  obtain ⟨hp,hu⟩ := progress hn hw
  rw [basis_next hn,Matrix.det_mul]
  exact ⟨mul_pos hd hp,mul_le_mul_of_nonneg_left hu hd.le⟩

end Frame
end
end BasisSampling.Geometry.Ellipsoid
