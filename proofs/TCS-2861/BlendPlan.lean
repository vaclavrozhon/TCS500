import DirectedPlan

/-! A fair binary choice between two decision trees costs one
comparison on a fresh coordinate. The extra coordinate plays no
role in the rest of the tree. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {n : ℕ} {α : Type}

def liftRow (u : Row n) : Row (n+1) :=
  ⟨u.bias,Fin.cons (α:=fun _ => ℚ) 0 u.coef⟩

lemma liftRow_val (u : Row n) (x : Vec n) (a : ℝ) :
    (liftRow u).val (put a x) = u.val x := by
  rw [Row.at_head]
  simp [liftRow,Row.drop]

def raise : Plan n α → Plan (n+1) α
  | .leaf a => .leaf a
  | .ask u t s => .ask (liftRow u) (raise t) (raise s)

@[simp] lemma depth_raise (t : Plan n α) : t.raise.depth = t.depth := by
  induction t <;> simp_all [raise,depth]

lemma answer_raise (t : Plan n α) (a : ℝ) (x : Vec n) :
    t.raise.answer (put a x) = t.answer x := by
  induction t <;> simp_all [raise,answer,liftRow_val]

def blend (t s : Plan n α) : Plan (n+1) α :=
  .ask ((Row.project 0).minus (Row.scalar (1/2))) t.raise s.raise

@[simp] lemma depth_blend (t s : Plan n α) :
    (blend t s).depth = max t.depth s.depth + 1 := by simp [blend,depth]

lemma answer_blend (t s : Plan n α) (a : ℝ) (x : Vec n) :
    (blend t s).answer (put a x) = if 1/2 ≤ a then t.answer x else s.answer x := by
  simp [blend,answer,answer_raise,sub_nonneg]

lemma put_unit (a : ℝ) (x : Vec n) :
    put a x ∈ unit (n+1) ↔ a ∈ Set.Ico 0 1 ∧ x ∈ unit n := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 trivial,fun i _ => by simpa using h i.succ trivial⟩
  · rintro ⟨ha,hx⟩ i _
    cases i using Fin.cases with
    | zero => simpa
    | succ i => simpa using hx i trivial

lemma blend_region (t s : Plan n α) (w : α) :
    (fun z : ℝ × Vec n => put z.1 z.2) ⁻¹' (blend t s).region w =
      (Set.Ico (1/2:ℝ) 1 ×ˢ t.region w) ∪ (Set.Ico (0:ℝ) (1/2) ×ˢ s.region w) := by
  ext ⟨a,x⟩
  simp only [Set.mem_preimage,region,Set.mem_inter_iff,Set.mem_ofPred_eq,put_unit,
    answer_blend,Set.mem_union,Set.mem_prod,Set.mem_Ico]
  split <;> constructor
  · rintro ⟨⟨⟨_,h⟩,hx⟩,hw⟩
    exact Or.inl ⟨⟨by assumption,h⟩,hx,hw⟩
  · rintro (⟨⟨_,h⟩,hx,hw⟩|⟨⟨_,h⟩,_,_⟩)
    · exact ⟨⟨⟨by linarith,h⟩,hx⟩,hw⟩
    · linarith
  · rintro ⟨⟨⟨h,_⟩,hx⟩,hw⟩
    exact Or.inr ⟨⟨h,by linarith⟩,hx,hw⟩
  · rintro (⟨⟨h,_⟩,_,_⟩|⟨⟨h,k⟩,hx,hw⟩)
    · contradiction
    · exact ⟨⟨⟨h,by linarith⟩,hx⟩,hw⟩

lemma region_measurable (t : Plan n α) (w : α) : MeasurableSet (t.region w) :=
  (unit_measurable n).inter (t.answer_measurable w)

lemma put_preserving (n : ℕ) :
    MeasurePreserving (fun z : ℝ × Vec n => put z.1 z.2) (volume.prod volume) volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : (fun z : ℝ × Vec n => put z.1 z.2) = e := by
    funext z j
    unfold e
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_zero]
    rfl
  rw [he]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

theorem chance_blend (t s : Plan n α) (w : α) :
    (blend t s).chance w = (t.chance w + s.chance w)/2 := by
  have hd : Disjoint (Set.Ico (1/2:ℝ) 1 ×ˢ t.region w)
      (Set.Ico (0:ℝ) (1/2) ×ˢ s.region w) :=
    Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h.1.1) h'.1.2
  have h0 : volume (Set.Ico (0:ℝ) (1/2)) = ENNReal.ofReal (1/2) := by
    rw [Real.volume_Ico,sub_zero]
  have h1 : volume (Set.Ico (1/2:ℝ) 1) = ENNReal.ofReal (1/2) := by
    rw [Real.volume_Ico,show (1:ℝ) - 1/2 = 1/2 by norm_num]
  simp only [chance,vol,measureReal_def]
  rw [←(put_preserving n).measure_preimage ((blend t s).region_measurable w).nullMeasurableSet,
    blend_region,measure_union hd (measurableSet_Ico.prod (s.region_measurable w)),
    Measure.prod_prod,Measure.prod_prod,h0,h1,ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unit_finite (s:=t.region w) Set.inter_subset_left))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unit_finite (s:=s.region w) Set.inter_subset_left)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  ring

end BasisSampling.Geometry.Exact.Binary.Plan
