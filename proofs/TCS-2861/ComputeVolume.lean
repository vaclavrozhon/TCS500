import ComputeStep

/-! Correctness of the executable volume routine. The empty-dimensional
case measures a point by one and the empty set by zero. No test for
interior points or positive dimensional faces is needed. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

def volumeOf (p : RegionData n) : ℚ := compute n p []

noncomputable section
open scoped Classical

lemma point_value (a : Factors 0) (x : Vec 0) :
    product a x = ((a.map Row.bias).prod:ℚ) := by
  induction a with
  | nil => simp
  | cons u us ih => simp [Row.val,ih]

lemma correct_zero : Correct (compute 0) := by
  intro p _ _ a
  have he (x : Vec 0) : x ∈ feasible p ↔ ∀ u ∈ p, 0 ≤ u.bias := by
    simp [feasible,Row.val]
  rw [compute]
  split
  next h =>
    have hP : feasible p = Set.univ := Set.eq_univ_of_forall (fun x => (he x).mpr h)
    have hv : (volume : Measure (Vec 0)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = _
      simp
    rw [hP,setIntegral_univ]
    simp_rw [point_value]
    rw [integral_const,measureReal_def,hv,ENNReal.toReal_one,one_smul]
  next h =>
    have hP : feasible p = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ((he x).mp hx)
    simp [hP]

theorem correct (n : ℕ) : Correct (compute n) := by
  induction n with
  | zero => exact correct_zero
  | succ n ih =>
    intro p hp hc a
    rw [compute,expand_exact hc (heights_exact ih hp hc)]
    simp [term,powerTerm]

lemma compact_feasible (p : RegionData n) (hp : caged p) : IsCompact (feasible p) := by
  have hclosed : IsClosed (feasible p) := by
    have h : feasible p = ⋂ u ∈ p, {x | 0 ≤ u.val x} := by ext x; simp [feasible]
    rw [h]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const u.affine.cont
  refine (isCompact_Icc (a := (fun _ : Fin n => (-2:ℝ))) (b := fun _ => (2:ℝ))).of_isClosed_subset
    hclosed ?_
  exact fun x hx => ⟨fun i => (abs_le.mp (hp x hx i)).1,fun i => (abs_le.mp (hp x hx i)).2⟩

theorem volumeOf_eq (p : RegionData n) (hp : caged p) :
    (volumeOf p:ℝ) = vol (feasible p) := by
  rw [volumeOf,correct n _ hp (compact_feasible p hp)]
  simp [vol]

end
end Compute
end BasisSampling.Geometry.Exact
