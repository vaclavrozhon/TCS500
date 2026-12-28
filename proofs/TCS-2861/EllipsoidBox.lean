import IntegerUpdate

/-! A determinant lower bound whenever a whole coordinate box is
still feasible. The unit Euclidean ball is bounded by the coordinate
cube, so we need no formula for the volume of a sphere. -/
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}

def block (u : Fin n → ℝ) (δ : ℝ) := Set.Icc u (fun i => u i + δ)

lemma block_volume (u : Fin n → ℝ) {δ : ℝ} (hd : 0 ≤ δ) :
    (volume (block u δ)).toReal = δ^n := by
  have he : u ≤ (fun i => u i + δ) := fun i => le_add_of_nonneg_right hd
  rw [block,Real.volume_Icc_pi_toReal he]
  simp

lemma ball_inside : ball n ⊆ block (-1) 2 := by
  intro z hz
  constructor
  · intro i
    exact (abs_le.mp (coordinate hz i)).1
  · intro i
    simp only [Pi.neg_apply,Pi.one_apply]
    linarith [(abs_le.mp (coordinate hz i)).2]

theorem volume_bound {E : Frame n} {u : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : block u δ ⊆ E.region) (he : 0 ≤ E.basis.det) :
    δ^n ≤ E.basis.det * 2^n := by
  let A := E.basis.mulVec '' block (-1) 2
  have hh : block u δ ⊆ (fun x => x + (-E.center)) ⁻¹' A := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := h hx
    refine ⟨z,ball_inside hz,?_⟩
    unfold Frame.point
    dsimp only
    rw [add_comm E.center,add_neg_cancel_right]
  have hm := measure_mono (μ:=volume) hh
  have ha : volume A = ENNReal.ofReal |E.basis.det| * volume (block (-1 : Fin n → ℝ) 2) := by
    rw [←LinearMap.det_toLin']
    exact Measure.addHaar_image_linearMap volume (Matrix.toLin' E.basis) _
  rw [measure_preimage_add_right,ha] at hm
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (show volume (block (-1 : Fin n → ℝ) 2) ≠ ⊤ from isCompact_Icc.measure_ne_top)) hm
  rw [block_volume u hδ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg he,block_volume _ (by norm_num)] at hu
  exact hu

def rounds (n B : ℕ) := rate n * ((B+n+1)*n+1)
def ratio (n : ℕ) : ℝ := 1 - 1/(rate n : ℝ)

lemma rate_ge (hn : 0 < n) : (1:ℝ) ≤ rate n := by
  exact_mod_cast (show 0 < rate n by unfold rate; positivity)

lemma ratio_nn (hn : 0 < n) : 0 ≤ ratio n :=
  sub_nonneg.mpr (div_le_self zero_le_one (rate_ge hn))

lemma converge (hn : 0 < n) (k : ℕ) :
    ratio n ^ (rate n*k) ≤ 1/(2:ℝ)^k := by
  have hr : 0 < (rate n:ℝ) := lt_of_lt_of_le zero_lt_one (rate_ge hn)
  have he : ratio n ≤ Real.exp (-(1/(rate n:ℝ))) := by
    rw [ratio,sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have hu := pow_le_pow_left₀ (ratio_nn hn) he (rate n*k)
  rw [←Real.exp_nat_mul,Nat.cast_mul,show (rate n:ℝ) * k * -(1/(rate n:ℝ)) = -(k:ℝ)
    by field_simp,Real.exp_neg,←one_div] at hu
  exact hu.trans (one_div_le_one_div_of_le (by positivity) (by
    simpa only [←Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) k))

end
end BasisSampling.Geometry.Ellipsoid
