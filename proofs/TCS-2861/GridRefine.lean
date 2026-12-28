import ExpectedStage

/-! Appending one bit in every coordinate refines a prefix into
equally likely children. Averaging over a uniform parent and fresh
bits is exactly the uniform average at twice the resolution. -/
namespace BasisSampling.Geometry.Exact
namespace Binary
open MeasureTheory Set Compute
variable {n b : ℕ}

def child (i : Grid n b) (r : Grid n 2) : Grid n (b*2) :=
  fun j => finProdFinEquiv (i j, r j)

def refineGrid (n b : ℕ) : Grid n b × Grid n 2 ≃ Grid n (b*2) where
  toFun p := child p.1 p.2
  invFun x := (fun j => (finProdFinEquiv.symm (x j)).1, fun j => (finProdFinEquiv.symm (x j)).2)
  left_inv p := by simp [child]
  right_inv x := by funext j; exact finProdFinEquiv.apply_symm_apply (x j)

lemma child_digit (i : Grid n b) (r : Grid n 2) (j : Fin n) :
    (child i r j).val = (r j).val + 2*(i j).val := rfl

lemma child_box (i : Grid n b) (r : Grid n 2) : box (child i r) ⊆ box i := by
  intro x hx j
  have hh := hx j
  rw [child_digit] at hh
  have h : ((r j).val:ℝ) ≤ 1 := by exact_mod_cast (show (r j).val ≤ 1 by omega)
  have hn := Nat.cast_nonneg (α:=ℝ) (r j).val
  push_cast at hh
  constructor <;> linarith

lemma child_union (hb : 0 < b) (i : Grid n b) :
    (⋃ r, box (child i r)) = box i := by
  refine Set.Subset.antisymm (Set.iUnion_subset (child_box i)) ?_
  intro x hx
  have hu := box_inside hb i hx
  rw [←grid_partition (show 0 < b*2 by omega)] at hu
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
  obtain ⟨⟨z,r⟩,rfl⟩ := (refineGrid n b).surjective j
  change x ∈ box (child z r) at hj
  have he : z = i := by
    by_contra h
    exact Set.disjoint_left.mp (box_disjoint h) (child_box z r hj) hx
  subst z
  exact Set.mem_iUnion.mpr ⟨r,hj⟩

lemma children_disjoint (i : Grid n b) {r s : Grid n 2} (h : r ≠ s) :
    Disjoint (box (child i r)) (box (child i s)) := by
  apply box_disjoint
  intro he
  exact h (congrArg Prod.snd ((refineGrid n b).injective
    (show refineGrid n b (i,r) = refineGrid n b (i,s) from he)))

noncomputable section

def mean (f : Grid n b → ℝ) := (∑ i, f i) / (b:ℝ)^n
def nextMean (g : Grid n (b*2) → ℝ) (i : Grid n b) :=
  mean (fun r : Grid n 2 => g (child i r))

lemma mean_constant (hb : 0 < b) (a : ℝ) : mean (fun _ : Grid n b => a) = a := by
  simp only [mean,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow]
  exact mul_div_cancel_left₀ a (by positivity)

lemma mean_next (g : Grid n (b*2) → ℝ) : mean (nextMean g) = mean g := by
  have he : ∑ z : Grid n b × Grid n 2, g (child z.1 z.2) = ∑ i, g i :=
    Equiv.sum_comp (refineGrid n b) g
  rw [Fintype.sum_prod_type] at he
  change (∑ i : Grid n b, (∑ r : Grid n 2, g (child i r)) / ((2:ℕ):ℝ)^n) / (b:ℝ)^n = _
  rw [←Finset.sum_div,he,mean,Nat.cast_mul,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Binary
end BasisSampling.Geometry.Exact
