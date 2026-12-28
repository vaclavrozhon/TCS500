import Splice

/-! The inverse slack factors on opposite sides of a tight cut depend
only on the corresponding order pieces. Both the unnormalized function
and the normalization therefore factor over the cut. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pieces
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {a b k : ℕ}
open Walk.Tensor

def indices (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :=
  (free I p r).filter (fun j => a ≤ j ∧ j < b)

def raw (σ : Segment I p r a b) :=
  ∏ j ∈ indices I p r a b, (slack I p (pre σ.val.val j))⁻¹

def partLaw (σ : Segment I p r a b) :=
  raw σ / ∑ τ : Segment I p r a b, raw τ

lemma raw_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Segment I p r a b) : 0 < raw σ := by
  apply prod_pos
  intro j hj
  exact inv_pos.mpr (BitsDraw.scaled_pos hm hp hr σ.val j (mem_filter.mp hj).1)

lemma raw_split (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r)
    (σ : Segment I p r a b) : raw σ = raw (front hk σ)*raw (back hk σ) := by
  have he : indices I p r a b = indices I p r a k ∪ indices I p r k b := by
    ext j
    by_cases hj : j ∈ free I p r
    · simp only [indices,mem_filter,mem_union,hj,true_and]
      omega
    · simp [indices,hj]
  have hd : Disjoint (indices I p r a k) (indices I p r k b) := by
    apply disjoint_left.mpr
    intro j hj gj
    exact (not_lt.mpr (mem_filter.mp gj).2.1) (mem_filter.mp hj).2.2
  unfold raw
  rw [he,prod_union hd]
  congr 1
  · apply prod_congr rfl
    intro j hj
    have hu := small hk σ.val (BitsDraw.ref I p r) (mem_filter.mp hj).2.2.le
    change pre (front hk σ).val.val j = _ at hu
    rw [hu]
  · apply prod_congr rfl
    intro j hj
    have hu := large hk (BitsDraw.ref I p r) σ.val (mem_filter.mp hj).2.1
    change pre (back hk σ).val.val j = _ at hu
    rw [hu]

lemma partition_split (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r) :
    (∑ σ : Segment I p r a b, raw σ) =
      (∑ u : Segment I p r a k, raw u)*(∑ v : Segment I p r k b, raw v) := by
  let e := splitAt ha hb hk
  let g (x : Segment I p r a k × Segment I p r k b) := raw x.1*raw x.2
  have h : (∑ σ, raw σ) = ∑ x, g x :=
    Fintype.sum_equiv e raw g (raw_split ha hb hk)
  rw [h,Fintype.sum_prod_type,sum_mul]
  simp only [g,mul_sum]

theorem independent_parts (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r)
    (σ : Segment I p r a b) :
    partLaw σ = joint partLaw partLaw (splitAt ha hb hk σ) := by
  change partLaw σ = partLaw (front hk σ)*partLaw (back hk σ)
  unfold partLaw
  rw [raw_split ha hb hk,partition_split ha hb hk,div_mul_div_comm]

def whole (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :
    Admissible I p r ≃ Segment I p r 0 n where
  toFun σ := ⟨σ,fun i hi => by omega⟩
  invFun σ := σ.val
  left_inv _ := rfl
  right_inv _ := rfl

lemma end_tight (hm : matroid I) (hp : Promised I p) (r : Order n) :
    n ∈ tight I p r := by
  simp [tight,slack_full hm hp]

lemma whole_raw (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r) :
    raw (whole I p r σ) = weight I p r σ.val := by
  have he : indices I p r 0 n = free I p r := by
    apply filter_true_of_mem
    intro j hj
    obtain ⟨h,h'⟩ := mem_sdiff.mp hj
    have hu := mem_range.mp h
    have hn : j ≠ n := fun e => h' (e.symm ▸ end_tight hm hp r)
    omega
  rw [raw,he,weight,if_pos σ.property]
  rfl

theorem whole_law (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) :
    stationary I p r σ = partLaw (whole I p r σ) := by
  let Z := ∑ τ, weight I p r τ
  have hz : 0 < Z := partition_pos hm hp hr
  have he : (∑ τ : Segment I p r 0 n, raw τ) = Z := by
    rw [←(whole I p r).sum_comp raw]
    have hu : ∀ τ : Admissible I p r, raw (whole I p r τ) = stationary I p r τ * Z := by
      intro τ
      rw [whole_raw hm hp,stationary,orderLaw]
      exact (div_mul_cancel₀ _ hz.ne').symm
    simp_rw [hu,←sum_mul,(stationary_law hm hp hr).2,one_mul]
  rw [partLaw,whole_raw hm hp,he]
  rfl

end Pieces
end
end BasisSampling.Program
