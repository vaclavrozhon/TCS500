import QueryRank

/-! Scale integer objectives by a positive constant to preserve
submodularity and minimizers. For the tight-set tests the common
denominator of the input suffices. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}

lemma scaled_sub {g : Subsets n → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Submodular g) (he : ∀ S, (f S:ℝ) = a * g S) : Sub f := by
  intro S T
  simp only [he,←mul_add]
  exact mul_le_mul_of_nonneg_left (hg _ _) ha.le

lemma scaled_min {g : Subsets n → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : Submodular g) (he : ∀ S, (f S:ℝ) = a * g S)
    (hn : 0 < n) {B : ℕ} (hB : Size f B) (S : Subsets n) :
    g (minimize f B) ≤ g S := by
  have hh : (f (minimize f B):ℝ) ≤ (f S:ℝ) := by
    exact_mod_cast minimize_le hn (scaled_sub ha hg he) hB S
  rw [he,he] at hh
  exact (mul_le_mul_iff_right₀ ha).mp hh

def forceZ (O : Subsets n → Bool) (p : Fin n → ℚ) (i j : Fin n) (S : Subsets n) : ℤ :=
  slackZ O p S + (Program.denom p:ℤ)*((if i ∈ S then 0 else 1) + (if j ∈ S then 1 else 0))

lemma forceZ_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ)
    (i j : Fin n) (S : Subsets n) :
    (forceZ O p i j S:ℝ) = (Program.denom p:ℝ) * forceTest I p i j S := by
  unfold forceZ forceTest Polar.mark
  rw [Int.cast_add,slackZ_eq hm ho]
  split_ifs <;> push_cast <;> ring

lemma denom_budget (p : Fin n → ℚ) : (Program.denom p:ℝ) ≤ 2^N p := by
  exact_mod_cast (denom_le p).trans (Nat.pow_le_pow_right (by decide)
    (show (encode p).length ≤ N p by unfold N; omega))

lemma dim_budget (p : Fin n → ℚ) : (n:ℝ) + 2 ≤ 2^N p := by
  have h : n+2 ≤ N p := by unfold N; omega
  exact_mod_cast h.trans Nat.lt_two_pow_self.le

lemma forceZ_size (hm : matroid I) (ho : Agrees O I) (hp : Promised I p) (i j : Fin n) :
    Size (forceZ O p i j) (2*N p) := by
  intro S
  rw [forceZ_eq hm ho,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Program.denom p:ℝ)),
    two_mul,pow_add]
  apply mul_le_mul (denom_budget p) _ (abs_nonneg _) (by positivity)
  have hlo := slack_nonneg hm hp S
  have hhi := slack_le hp S
  have hu := dim_budget p
  apply abs_le.mpr
  unfold forceTest Polar.mark
  split_ifs <;> constructor <;> linarith

def forced (O : Subsets n → Bool) (p : Fin n → ℚ) (i : Fin n) : Subsets n :=
  univ.filter (fun j => 0 < forceZ O p i j (minimize (forceZ O p i j) (2*N p)))

theorem forced_eq (hn : 0 < n) (hm : matroid I) (ho : Agrees O I)
    (hp : Promised I p) (i : Fin n) : forced O p i = requiresSet I p i := by
  ext j
  have hd : (0:ℝ) < Program.denom p := by exact_mod_cast denom_pos p
  let M := minimize (forceZ O p i j) (2*N p)
  have hu : ∀ S, forceTest I p i j M ≤ forceTest I p i j S :=
    scaled_min hd (submodular_force hm p i j) (forceZ_eq hm ho p i j)
      hn (forceZ_size hm ho hp i j)
  rw [force_oracle hm hp i j M hu]
  simp only [forced,mem_filter,mem_univ,true_and]
  change 0 < forceZ O p i j M ↔ _
  rw [← Int.cast_pos (R:=ℝ),forceZ_eq hm ho,mul_pos_iff_of_pos_left hd]

end
end BasisSampling.Program.Minimize
