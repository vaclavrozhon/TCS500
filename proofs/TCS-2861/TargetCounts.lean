import WalkCounts

/-! Integer weights for the exact target. On a fixed maximal chain, the
number of free positions is common to all compatible orders. Clearing the
same denominator at each such position produces a product of positive
integers. Products omitting one order give a common integer table. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open scoped Classical
variable {α : Type} [Fintype α] {μ : α → ℝ}

def exceptOne (z : α → ℕ) (i : α) := ∏ j ∈ univ.erase i, z j

lemma omit_prod (z : α → ℕ) (i : α) : z i * exceptOne z i = ∏ j, z j :=
  mul_prod_erase _ _ (mem_univ i)

lemma omit_table {z : α → ℕ} (hm : law μ) (hz : ∀ i, 0 < z i)
    (eq : ∀ i j, (z i : ℝ) * μ i = z j * μ j) :
    records (exceptOne z) (∑ j, exceptOne z j) μ := by
  intro i
  have hc : ∀ j, (exceptOne z i : ℝ)*μ j = exceptOne z j*μ i := by
    intro j
    have hi : (0:ℝ) < z i := by exact_mod_cast hz i
    apply mul_left_cancel₀ hi.ne'
    have h : (z i : ℝ) * exceptOne z i = z j * exceptOne z j := by
      exact_mod_cast (omit_prod z i).trans (omit_prod z j).symm
    rw [←mul_assoc,h,mul_comm (z j:ℝ),mul_assoc,←eq i j]
    ring
  rw [Nat.cast_sum,sum_mul]
  simp_rw [←hc]
  rw [←mul_sum,hm.2,mul_one]

lemma omit_size {z : α → ℕ} {a b : ℕ} (hz : ∀ i, z i ≤ 2^a)
    (h : Fintype.card α ≤ 2^b) :
    ∑ i, exceptOne z i ≤ 2^(b+a*2^b) := by
  have hu : ∀ i, exceptOne z i ≤ 2^(a*2^b) := by
    intro i
    calc
      _ ≤ ∏ _j ∈ univ.erase i, 2^a := prod_le_prod
        (fun _ _ => Nat.zero_le _) (fun j _ => hz j)
      _ ≤ _ := by
        rw [prod_const,←pow_mul]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ ((card_le_univ _).trans h))
  calc
    _ ≤ ∑ _i : α, 2^(a*2^b) := sum_le_sum (fun i _ => hu i)
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul,pow_add]
      exact Nat.mul_le_mul_right _ h

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def scaled (I : Subsets n → Prop) (p : Fin n → ℚ) (S : Subsets n) :=
  ⌊(denom p:ℝ) * slack I p S⌋₊

lemma scaled_exact (hm : matroid I) (hp : Promised I p) (S : Subsets n) :
    (scaled I p S : ℝ) = denom p * slack I p S := by
  obtain ⟨z,hz⟩ := integral_slack I p S
  have hn : (0:ℝ) ≤ z := hz ▸ mul_nonneg (by positivity) (slack_nonneg hm hp S)
  have he : (0:ℤ) ≤ z := by exact_mod_cast hn
  have ht : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg he
  unfold scaled
  rw [hz,←ht,Nat.floor_natCast]

def zprod (σ : Admissible I p r) :=
  ∏ k ∈ free I p r, scaled I p (pre σ.val k)

lemma scaled_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) (k : ℕ) (hk : k ∈ free I p r) :
    0 < slack I p (pre σ.val k) :=
  lt_of_le_of_ne (slack_nonneg hm hp _) (not_tight hr σ.property hk).symm

lemma zprod_pos (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) : 0 < zprod σ := by
  unfold zprod
  apply prod_pos
  intro k hk
  have h : (0:ℝ) < scaled I p (pre σ.val k) := by
    rw [scaled_exact hm hp]
    exact mul_pos (by exact_mod_cast denom_pos p) (scaled_pos hm hp hr σ k hk)
  exact_mod_cast h

lemma zprod_bound (hm : matroid I) (hp : Promised I p)
    (σ : Admissible I p r) : zprod σ ≤ 2^(2*N p^2) := by
  have hs (S : Subsets n) : scaled I p S ≤ 2^(2*N p) := by
    have hd : denom p ≤ 2^N p := (denom_le p).trans
      (Nat.pow_le_pow_right (by decide) (by unfold N; omega))
    have h : (scaled I p S : ℝ) ≤ (2:ℝ)^(2*N p) := by
      rw [scaled_exact hm hp,two_mul,pow_add]
      exact mul_le_mul (by exact_mod_cast hd) ((slack_le hp _).trans (pow_size p))
        (slack_nonneg hm hp _) (by positivity)
    exact_mod_cast h
  calc
    _ ≤ ∏ _k ∈ free I p r, 2^(2*N p) := prod_le_prod
      (fun _ _ => Nat.zero_le _) (fun _ _ => hs _)
    _ ≤ _ := by
      rw [prod_const,←pow_mul,sq,←mul_assoc]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        ((free_le _ _ _).trans (n_le_N p)))

lemma z_weight (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (σ : Admissible I p r) : (zprod σ:ℝ) * weight I p r σ.val =
      (denom p:ℝ)^(free I p r).card := by
  rw [zprod,weight,if_pos σ.property,Nat.cast_prod,←prod_mul_distrib,←prod_const]
  apply prod_congr rfl
  intro i hi
  rw [scaled_exact hm hp,mul_assoc,mul_inv_cancel₀ (scaled_pos hm hp hr σ i hi).ne',mul_one]

def targetMass (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  ∑ σ : Admissible I p r, exceptOne zprod σ

theorem target_records (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    records (exceptOne zprod) (targetMass I p r) (stationary I p r) := by
  apply omit_table (stationary_law hm hp hr) (zprod_pos hm hp hr)
  intro i j
  unfold stationary orderLaw
  rw [←mul_div_assoc,←mul_div_assoc,z_weight hm hp hr,z_weight hm hp hr]

lemma card_bound (n : ℕ) : Fintype.card (Order n) ≤ 2^(n^2) := by
  change Fintype.card (Equiv.Perm (Fin n)) ≤ _
  rw [Fintype.card_perm,Fintype.card_fin,sq,pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem target_bound (hm : matroid I) (hp : Promised I p) (r : Order n) :
    targetMass I p r ≤ 2^(n^2 + 2*N p^2*2^(n^2)) := by
  apply omit_size (zprod_bound hm hp)
  have h : Fintype.card (Admissible I p r) ≤ Fintype.card (Order n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact h.trans (card_bound n)

end BitsDraw
end
end BasisSampling.Program
