import Separation

/-! The two proposals from nearby points have a common subcube
centered at the midpoint. All cubes have the same translation.
The argument allows any nonnegative dimension. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def cube (c : Space ι) (r : ℝ) (x : Space ι) :=
  Icc (fun i => x i + c i - r) (fun i => x i + c i + r)

def cubeVol (ι : Type) [Fintype ι] (r : ℝ) := (2*r)^Fintype.card ι
variable {r ρ : ℝ} {c x y : Space ι}

omit [Fintype ι] in
lemma cube_compact (c : Space ι) (r : ℝ) (x : Space ι) : IsCompact (cube c r x) :=
  isCompact_Icc

lemma cube_size (c : Space ι) (hr : 0 ≤ r) (x : Space ι) :
    vol (cube c r x) = cubeVol ι r := by
  have he : (fun i => x i + c i - r) ≤ (fun i => x i + c i + r) := by
    intro i
    dsimp
    linarith
  rw [vol,measureReal_def,cube,Real.volume_Icc_pi_toReal he]
  simp [show ∀ z : ℝ, z + r - (z - r) = 2*r from fun _ => by ring,cubeVol]

lemma cube_pos (ι : Type) [Fintype ι] (hr : 0 < r) : 0 < cubeVol ι r := by
  unfold cubeVol
  positivity

lemma reduced_cube (hr : 0 < r) (hs : ρ ≤ 2*r)
    (h : (Fintype.card ι:ℝ) * ρ ≤ r/2) :
    3/4 * cubeVol ι r ≤ cubeVol ι (r-ρ/2) := by
  let d := Fintype.card ι
  have h₀ : -2 ≤ -(ρ/(2*r)) := by
    have := (div_le_one (by positivity : 0 < 2*r)).mpr hs
    linarith
  have h₁ : (d:ℝ) * (ρ/(2*r)) ≤ 1/4 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*r)]
    linarith
  have hl : (3:ℝ)/4 ≤ (1 + -(ρ/(2*r)))^d :=
    le_trans (by linarith) (one_add_mul_le_pow h₀ d)
  have he : 2*(r-ρ/2) = (1 + -(ρ/(2*r)))*(2*r) := by
    have := (show 2*r ≠ 0 by positivity)
    field_simp
    ring
  unfold cubeVol
  rw [he,mul_pow (1 + -(ρ/(2*r))) (2*r)]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem overlap (hr : 0 < r) (hs : ρ ≤ 2*r)
    (h : (Fintype.card ι:ℝ) * ρ ≤ r/2) (c : Space ι) (hp : ∀ i, |y i - x i| ≤ ρ) :
    3/4 * cubeVol ι r ≤ vol (cube c r x ∩ cube c r y) := by
  let m := fun i => (x i + y i)/2
  have hu : cube c (r-ρ/2) m ⊆ cube c r x ∩ cube c r y := by
    intro z hz
    obtain ⟨hl,hh⟩ := hz
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro i <;>
      have hs' := abs_le.mp (hp i) <;> have ha := hl i <;> have hb := hh i <;>
      dsimp [m] at ha hb ⊢ <;> linarith
  refine (reduced_cube hr hs h).trans ?_
  rw [←cube_size c (by linarith : 0 ≤ r-ρ/2) m]
  exact measureReal_mono hu ((cube_compact _ _ _).inter (cube_compact _ _ _)).measure_ne_top

end
end BasisSampling.Geometry
