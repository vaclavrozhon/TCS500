import CellNull

/-! Compactness and positive volume, including the zero-dimensional case. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory

lemma compact_simplex (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    IsCompact (simplex I p r) := by
  apply (isCompact_Icc (a := (0 : Vector I p r)) (b := 1)).of_isClosed_subset
  · rw [simplex,Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))).inter
      (isClosed_le (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  · intro x hx
    refine ⟨hx.1,fun j => le_trans ?_ hx.2⟩
    exact single_le_sum (f:=x) (fun i _ => hx.1 i) (mem_univ j)

lemma positive_simplex (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    0 < volume.real (simplex I p r) := by
  let S : Set (Vector I p r) := {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1}
  have ho : IsOpen S := by
    unfold S
    rw [Set.ofPred_and,Set.ofPred_forall]
    exact (isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))).inter
      (isOpen_lt (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const)
  have hn : S.Nonempty := by
    let d := Fintype.card (Axis I p r)
    refine ⟨fun _ => 1/((d:ℝ)+1),fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,←mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hu : S ⊆ simplex I p r := fun _ h => ⟨fun j => (h.1 j).le,h.2.le⟩
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono hu)))
    (compact_simplex I p r).measure_ne_top

lemma compact_cell (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) : IsCompact (cell σ τ) := by
  rw [cell_image hm hp hr]
  exact (compact_simplex I p r).image (Matrix.toLin' (cellMap σ τ)).continuous_of_finiteDimensional

lemma compact_body (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) : IsCompact (body τ) := by
  rw [cover hm hp]
  exact isCompact_iUnion (fun σ => compact_cell hm hp hr σ τ)

theorem volume_cell (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ τ : Admissible I p r) :
    volume.real (cell σ τ) = weight I p r σ.val * volume.real (simplex I p r) := by
  rw [measureReal_def,cell_image hm hp hr,image_volume,jacobian hm hp hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (weight_pos hm hp hr σ.property).le]
  rfl

end Polar
end
end BasisSampling.Program
