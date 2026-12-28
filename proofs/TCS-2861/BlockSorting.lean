import FrameMinimum

/-! Sorting within the blocks between tight prefixes. The
primary key counts tight boundaries preceding the element.
The secondary key can be any ordered type. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

def cutsZ (O : Subsets n → Bool) (p : Fin n → ℚ) (r : Order n) :=
  (range (n+1)).filter (fun k => slackZ O p (pre r k) = 0)

lemma cuts_eq (hm : matroid I) (ho : Agrees O I) (p : Fin n → ℚ) (r : Order n) :
    cutsZ O p r = tight I p r := by
  ext k
  have hd : (0:ℝ) < Program.denom p := by exact_mod_cast denom_pos p
  simp only [cutsZ,tight,mem_filter]
  rw [← Int.cast_eq_zero (α:=ℝ),slackZ_eq hm ho,mul_eq_zero,or_iff_right hd.ne']

def sectionOf (t : Finset ℕ) (k : ℕ) := (t.filter (· ≤ k)).card

lemma section_lt {t : Finset ℕ} {a b k : ℕ} (ht : k ∈ t) (ha : a < k) (hb : k ≤ b) :
    sectionOf t a < sectionOf t b := by
  have h : t.filter (· ≤ a) ⊆ t.filter (· ≤ b) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans (ha.le.trans hb)⟩
  exact Finset.card_lt_card ((ssubset_iff_of_subset h).mpr
    ⟨k,mem_filter.mpr ⟨ht,hb⟩,fun e => ha.not_ge (mem_filter.mp e).2⟩)

lemma adjacent_eq {t : Finset ℕ} {k : ℕ} (hk : k ∉ t) :
    sectionOf t (k-1) = sectionOf t k := by
  unfold sectionOf
  congr 1
  ext j
  simp only [mem_filter]
  have h : j ∈ t → j ≠ k := fun hj e => hk (e ▸ hj)
  grind

variable {α : Type} [LinearOrder α]

def byBlock (t : Finset ℕ) (r : Order n) (x : Fin n → α) : Order n :=
  (Tuple.sort (fun i => toLex (sectionOf t (r i).val,x i))).symm

lemma ordered {t : Finset ℕ} {x : Fin n → α} {i j : Fin n}
    (h : byBlock t r x i ≤ byBlock t r x j) :
    sectionOf t (r i).val < sectionOf t (r j).val ∨
    sectionOf t (r i).val = sectionOf t (r j).val ∧ x i ≤ x j := by
  have hh := Tuple.monotone_sort (fun k => toLex (sectionOf t (r k).val,x k)) h
  simpa only [byBlock,Function.comp_apply,Equiv.apply_symm_apply,Prod.Lex.toLex_le_toLex] using hh

lemma sorted_compatible (t : Finset ℕ) (ht : t = tight I p r) (x : Fin n → α) :
    compatible I p r (byBlock t r x) := by
  intro k hk
  by_contra he
  obtain ⟨i,j,hi,hj,hi',hj'⟩ := reversed he
  have hleft := (mem_pre.mp hi).trans_le (le_of_not_gt (mt mem_pre.mpr hj))
  have hright := section_lt (ht.symm ▸ hk : k ∈ t) (mem_pre.mp hj')
    (le_of_not_gt (mt mem_pre.mpr hi'))
  rcases ordered (Fin.le_def.mpr hleft.le) with h|h
  · exact hright.not_ge h.le
  · exact hright.not_ge h.1.le

lemma section_preserved (σ : Admissible I p r) (i : Fin n) :
    sectionOf (tight I p r) (r i).val = sectionOf (tight I p r) (σ.val i).val := by
  unfold sectionOf
  congr 1
  ext k
  simp only [mem_filter]
  by_cases hk : k ∈ tight I p r
  · have hh : (σ.val i).val < k ↔ (r i).val < k := by
      rw [←mem_pre,←mem_pre,σ.property k hk]
    exact and_congr_right fun _ => by rw [←not_lt,←not_lt,hh]
  · simp [hk]

end
end BasisSampling.Program.Minimize
