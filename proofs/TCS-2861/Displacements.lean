import ScaledBody

/-! A displacement cube inside the body from every point of the
contracted core. The parameter d is any upper bound at least one on
the dimension. Thus these constants also work in dimension zero. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def step (d : ℝ) := 1/(2*d)
def factor (d : ℝ) := 1-step d
def radius (d : ℝ) := 1/(8*d^2)
def center (ι : Type) (d : ℝ) : Space ι := fun _ => 2 * radius d
def sep (d : ℝ) := 1/(16*d^3)
def gain (d : ℝ) := 1/(128*d^3)
def conduct (d : ℝ) := 1/(65536*d^3)

variable {d : ℝ}
lemma radius_pos (hd : 1 ≤ d) : 0 < radius d := by
  have ha : 0 < d := by linarith
  unfold radius
  positivity

lemma factor_bounds (hd : 1 ≤ d) : 0 ≤ factor d ∧ factor d ≤ 1 := by
  have ha : 0 < d := by linarith
  unfold factor step
  constructor
  · rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  · exact sub_le_self _ (by positivity)

lemma core_fraction (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d) :
    1/2 ≤ factor d ^ Fintype.card ι := by
  have ha : 0 < d := by linarith
  have he : (Fintype.card ι:ℝ)*step d ≤ 1/2 := by
    rw [step,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [factor,sub_eq_add_neg]
  have hl := (factor_bounds hd).1
  unfold factor at hl
  exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -step d) _)

lemma constants (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d) :
    sep d ≤ 2*radius d ∧ (Fintype.card ι:ℝ) * sep d ≤ radius d / 2 ∧
    0 < gain d ∧ gain d < 1 ∧ 4 * gain d < sep d ∧
    0 < conduct d ∧ conduct d ≤ 1 ∧ conduct d = gain d/512 := by
  have ha : 0 < d := by linarith
  have h₃ : 1 ≤ d^3 := one_le_pow₀ hd
  unfold sep radius gain conduct
  refine ⟨?_,?_,by positivity,?_,?_,by positivity,?_,?_⟩ <;> field_simp <;> linarith

lemma Shape.cube_in (h : Shape A) (hd : 1 ≤ d) (hk : (Fintype.card ι:ℝ) ≤ d)
    {x : Space ι} (hx : x ∈ shrink (factor d) A) :
    cube (center ι d) (radius d) x ⊆ A := by
  have hd' : 0 < d := by linarith
  have ht : 0 < step d := by unfold step; positivity
  have hr := radius_pos hd
  have hf := (factor_bounds hd).1
  have eq : step d * (1/d) = 4*radius d := by
    unfold step radius
    field_simp
    ring
  intro z hz
  let w := fun i => (z i - x i) / step d
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ 1/d := by
    have hl := hz.1 i
    have hu := hz.2 i
    dsimp [center] at hl hu
    unfold w
    exact ⟨div_nonneg (by linarith) ht.le,(div_le_iff₀ ht).mpr (by linarith)⟩
  have hin : w ∈ A := by
    apply h.inside _ (fun i => (hw i).1)
    refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hw i).2)) ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact (div_le_one hd').mpr hk
  obtain ⟨y,hy,he⟩ := hx
  have hz' : z = factor d • y + step d • w := by
    change factor d • y = x at he
    rw [he]
    funext i
    simp [w,mul_div_cancel₀ _ ht.ne']
  rw [hz']
  exact h.convex hy hin hf ht.le (sub_add_cancel _ _)

end
end BasisSampling.Geometry
