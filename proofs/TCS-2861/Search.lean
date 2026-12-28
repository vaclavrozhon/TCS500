import Submodular

/-! Each row of the column replacement test can be queried with two
submodular minimizations. The search ranges over all subsets of the
original ground set, including sets that are not compatible prefixes. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def mark (S : Subsets n) : Score n := fun i => if i ∈ S then 1 else 0
def ray (τ : Admissible I p r) (S : Subsets n) := gaps τ (mark S)

lemma mark_union (S T : Subsets n) :
    mark (S ∪ T) + mark (S ∩ T) = mark S + mark T := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [mark,hs,ht]

lemma ray_union (τ : Admissible I p r) (S T : Subsets n) :
    ray τ (S ∪ T) + ray τ (S ∩ T) = ray τ S + ray τ T := by
  have he (y z : Score n) : gaps τ (y+z) = gaps τ y + gaps τ z := by
    funext j
    simp only [Pi.add_apply,gaps,diff,pos]
    split_ifs <;> ring
  unfold ray
  rw [←he,mark_union,he]

def testValue (τ : Admissible I p r) (V : Square I p r) (i : Axis I p r)
    (ε : ℝ) (S : Subsets n) : ℝ :=
  2 * |V.det| * slack I p S - ε * cofactor V i (ray τ S)

theorem submodular_test (hm : matroid I) (τ : Admissible I p r) (V : Square I p r)
    (i : Axis I p r) (ε : ℝ) : Submodular (testValue τ V i ε) := by
  intro S T
  have he := congrArg (cofactor V i) (ray_union τ S T)
  rw [map_add,map_add] at he
  have hl := mul_le_mul_of_nonneg_left (slack_submodular hm p S T)
    (show 0 ≤ 2*|V.det| by positivity)
  have he' := congrArg (fun y => ε*y) he
  unfold testValue
  linarith

lemma ray_pre (hm : matroid I) (hp : Promised I p) (σ τ : Admissible I p r)
    (j : Axis I p r) :
    ray τ (pre σ.val j.val) = (transform τ σ).col j := by
  funext i
  rw [ray,←slope_value hm hp]
  change pairing _ _ = prefixSum σ.val (slope τ i) j.val
  simp [pairing,prefixSum,mark,←sum_filter,pre]

lemma ray_cost (hm : matroid I) (σ : Admissible I p r) (S : Subsets n) :
    cost σ (gaps σ (mark S)) ≤ slack I p S := by
  have he : cost σ (gaps σ (mark S)) = pairing (normal σ) (mark S) := by
    rw [flat_eval (normal_flat hm σ) σ]
    unfold cost eval
    refine sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp j.property).1)
    rw [col,greedy_eq hm _ _ hj]
  rw [he]
  have h : pairing (normal σ) (mark S) = ((chosen I σ.val ∩ S).card:ℝ) -
      ∑ i ∈ S, (p i:ℝ) := by
    have h' : pairing (normal σ) (mark S) = ∑ i ∈ S, normal σ i := by
      simp [pairing,mark]
    rw [h']
    unfold normal
    rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [show S.filter (fun i => i ∈ chosen I σ.val) = chosen I σ.val ∩ S by
      ext i; simp [and_comm]]
  rw [h,slack]
  refine sub_le_sub ?_ le_rfl
  exact_mod_cast rk_ge (inter_subset_right (s₁:=chosen I σ.val) (s₂:=S))
    (hm.2.1 _ _ inter_subset_left (chosen_base hm σ.val).1)

end Polar
end
end BasisSampling.Program
