import BlockAssembly

/-! Gap coordinates for all blocks simultaneously. A functional that
vanishes on each tight reference prefix cannot see a jump in score
between blocks. Its value is recovered from the free gaps alone. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

abbrev Axis (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  {j : ℕ // j ∈ free I p r}
abbrev Vector (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Axis I p r → ℝ
abbrev Score (n : ℕ) := Fin n → ℝ

def Flat (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (c : Score n) :=
  ∀ k ∈ tight I p r, ∑ i ∈ pre r k, c i = 0

def pos (σ : Order n) (y : Score n) (k : ℕ) :=
  if h : k < n then y (σ.symm ⟨k,h⟩) else 0
def diff (σ : Order n) (y : Score n) (k : ℕ) :=
  pos σ y (k-1) - pos σ y k

def pairing (c y : Score n) := ∑ i, c i * y i
def prefixSum (σ : Order n) (c : Score n) (k : ℕ) := ∑ i ∈ pre σ k, c i

lemma sum_parts (f y : ℕ → ℝ) (hf : f 0 = 0) (hy : y n = 0) :
    (∑ k ∈ range n, (f (k+1)-f k)*y k) =
      ∑ k ∈ range (n+1), f k * (y (k-1)-y k) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib]
  conv_rhs =>
    lhs
    rw [sum_range_succ']
  conv_rhs =>
    rhs
    rw [sum_range_succ]
  simp [hf,hy]

lemma increment (σ : Order n) (c : Score n) (k : Fin n) :
    prefixSum σ c (k.val+1) - prefixSum σ c k.val = c (σ.symm k) := by
  have he := pre_step σ (σ.symm k)
  rw [Equiv.apply_symm_apply] at he
  rw [prefixSum,prefixSum,he,sum_insert (by simp)]
  ring

lemma by_parts (σ : Order n) (c y : Score n) :
    pairing c y = ∑ k ∈ range (n+1), prefixSum σ c k * diff σ y k := by
  have h := sum_parts (n:=n) (prefixSum σ c) (pos σ y)
    (by simp [prefixSum]) (by simp [pos])
  unfold diff
  rw [←h,←Fin.sum_univ_eq_sum_range]
  unfold pairing
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  rw [increment,pos,dif_pos (σ i).isLt,Equiv.symm_apply_apply]

def col (σ : Admissible I p r) (c : Score n) (j : Axis I p r) := prefixSum σ.val c j.val
def gaps (σ : Admissible I p r) (y : Score n) (j : Axis I p r) := diff σ.val y j.val
def eval (σ : Admissible I p r) (c : Score n) (x : Vector I p r) :=
  ∑ j : Axis I p r, col σ c j * x j

theorem flat_eval {c : Score n} (hc : Flat I p r c) (σ : Admissible I p r) (y : Score n) :
    pairing c y = eval σ c (gaps σ y) := by
  rw [by_parts σ.val]
  let S := free I p r
  let f (k : ℕ) := prefixSum σ.val c k * diff σ.val y k
  have h : ∀ i, i ∈ S ↔ i ∈ free I p r := fun _ => Iff.rfl
  change _ = ∑ j : Axis I p r, f j.val
  rw [←sum_subtype S h f]
  symm
  apply sum_subset sdiff_subset
  intro k hk he
  have ht : k ∈ tight I p r := by
    by_contra ht
    exact he (mem_sdiff.mpr ⟨hk,ht⟩)
  unfold f prefixSum
  rw [σ.property k ht,hc k ht,zero_mul]

def score (σ : Admissible I p r) (x : Vector I p r) (i : Fin n) :=
  ∑ j : Axis I p r, if i ∈ pre σ.val j.val then x j else 0

lemma evaluate (σ : Admissible I p r) (x : Vector I p r) (c : Score n) :
    pairing c (score σ x) = eval σ c x := by
  unfold pairing score eval col prefixSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [pre,sum_mul,sum_filter]

theorem invariant {c : Score n} (hc : Flat I p r c) (σ : Admissible I p r)
    (y : Score n) : pairing c (score σ (gaps σ y)) = pairing c y := by
  rw [evaluate,←flat_eval hc]

end Polar
end
end BasisSampling.Program
