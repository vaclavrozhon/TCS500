import Regression

/-! A bounded sum of tail probabilities promotes one-sided finite-time
bounds to equality of the platform suprema. Apply the bounds to all bit
strings to exclude every bad terminating path as well. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}
open AtlasA

abbrev Traces := (t : ℕ) → Cube t → Option Bits

def hit (X : Traces) (t : ℕ) (y : Bits) : ℝ :=
  avg fun u : Cube t => if X t u = some y then 1 else 0
def done (X : Traces) (t : ℕ) : ℝ :=
  avg fun u : Cube t => if (X t u).isSome then 1 else 0
def cost (X : Traces) (c : ℝ) : Prop :=
  ∀ t, (∑ j ∈ range t, (1 - done X j)) ≤ c

def prob (X : Traces) (S : Subsets n) : ℝ :=
  sSup {v : ℝ | ∃ t, v = hit X t (setBits S)}

def wordMass (Q : Subsets n → ℝ) (y : Bits) : ℝ :=
  ∑ S, if setBits S = y then Q S else 0

def Dominated (X : Traces) (Q : Subsets n → ℝ) :=
  ∀ t y, hit X t y ≤ wordMass Q y

lemma inject_bits : Function.Injective (setBits (n := n)) := by
  intro S T h
  have he := List.ofFn_injective h
  ext i
  have ht := congrFun he i
  simpa using ht

@[simp] lemma wordMass_set (Q : Subsets n → ℝ) (S : Subsets n) :
    wordMass Q (setBits S) = Q S := by
  simp [wordMass, inject_bits.eq_iff]

variable {X : Traces} {Q : Subsets n → ℝ} {c : ℝ}

lemma returns_positive {t : ℕ} {u : Cube t} {y : Bits} (h : X t u = some y) :
    0 < hit X t y := by
  unfold hit avg
  apply div_pos _ (by positivity)
  exact sum_pos' (fun i _ => by split <;> norm_num) ⟨u,mem_univ _,by rw [if_pos h]; norm_num⟩

lemma all_returns (hd : Dominated X Q) (hb : ∀ S, ¬ Base I S → Q S = 0)
    (t : ℕ) (u : Cube t) (y : Bits) (h : X t u = some y) : ∃ S, Base I S ∧ setBits S = y := by
  have hp := lt_of_lt_of_le (returns_positive h) (hd t y)
  by_contra he
  apply hp.ne'
  unfold wordMass
  refine sum_eq_zero fun S _ => ?_
  split_ifs with hs
  · exact hb _ (fun hS => he ⟨S,hS,hs⟩)
  · rfl

lemma done_sum (hd : Dominated X Q) (t : ℕ) :
    done X t = ∑ S : Subsets n, hit X t (setBits S) := by
  unfold done hit avg
  rw [← sum_div, sum_comm (s := (univ : Finset (Subsets n)))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  cases h : X t u with
  | none => simp [h]
  | some y =>
    have hp := lt_of_lt_of_le (returns_positive h) (hd t y)
    have he : ∃ S : Subsets n, setBits S = y := by
      by_contra! hne
      simp [wordMass,hne] at hp
    obtain ⟨S,rfl⟩ := he
    simp [h, inject_bits.eq_iff]

lemma no_positive_gap (hc : cost X c) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∀ t, ε ≤ 1 - done X t := by
  intro h
  obtain ⟨t,ht⟩ := exists_nat_gt (c/ε)
  have he : (∑ _j ∈ range t, ε) ≤ c := le_trans (sum_le_sum (fun j _ => h j)) (hc t)
  simp only [sum_const,card_range,nsmul_eq_mul] at he
  exact (not_lt_of_ge he) ((div_lt_iff₀ hε).mp ht)

theorem exact_clock (hc : cost X c) (hd : Dominated X Q) (hq : law Q) :
    (prob (n := n) X) = Q := by
  have upper : ∀ t (S : Subsets n), hit X t (setBits S) ≤ Q S :=
    fun t S => (hd t _).trans_eq (wordMass_set _ S)
  funext S
  have hb : ∀ x ∈ {v : ℝ | ∃ t, v = hit X t (setBits S)}, x ≤ Q S := by
    rintro x ⟨t,rfl⟩
    exact upper t S
  have hsup : prob X S ≤ Q S := csSup_le ⟨_,0,rfl⟩ hb
  refine le_antisymm hsup (le_of_not_gt fun h => ?_)
  apply no_positive_gap hc (Q S - prob X S) (sub_pos.mpr h)
  intro t
  have ht : hit X t (setBits S) ≤ prob X S := le_csSup ⟨_,hb⟩ ⟨t,rfl⟩
  rw [done_sum hd, ← hq.2, ← sum_sub_distrib]
  exact (sub_le_sub_left ht _).trans (single_le_sum
    (f := fun B => Q B - hit X t (setBits B))
    (fun B _ => sub_nonneg.mpr (upper t B)) (mem_univ S))

end
end BasisSampling
