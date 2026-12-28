import CellImage

/-! Sorting within the blocks. Maximize the sum of all free prefix
scores. An inversion at any free position would increase this sum.
Ties are allowed in the covering statement. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def objective (y : Score n) (σ : Admissible I p r) :=
  ∑ j ∈ free I p r, prefixSum σ.val y j

lemma prefix_next (σ : Order n) (y : Score n) (k : ℕ) (hk : k<n) :
    prefixSum σ y (k+1) = prefixSum σ y k + pos σ y k := by
  have h := increment σ y ⟨k,hk⟩
  rw [pos,dif_pos hk]
  exact (sub_eq_iff_eq_add'.mp h)

lemma sort_gap (hm : matroid I) (hp : Promised I p) (σ : Admissible I p r)
    (y : Score n) (hmax : ∀ τ : Admissible I p r, objective y τ ≤ objective y σ) (j : Axis I p r) :
    0 ≤ gaps σ y j := by
  obtain ⟨hpos,hlt⟩ := bounds hm hp j
  let k := j.val-1
  have hk : k+1 = j.val := by unfold k; omega
  have hk' : k<n := by omega
  let i := σ.val.symm ⟨k,hk'⟩
  have hi : (σ.val i).val = k := by simp [i]
  have hstep : (σ.val i).val+1 < n := by omega
  let u := move i σ.val
  have he (t : ℕ) (ht : t ≠ j.val) : pre σ.val t = pre u t :=
    same_pre i σ.val hstep t (by omega)
  have hc : compatible I p r u := by
    intro t ht
    have hu : t ≠ j.val := fun e => (mem_sdiff.mp j.property).2 (e ▸ ht)
    exact (he t hu).symm.trans (σ.property t ht)
  let τ : Admissible I p r := ⟨u,hc⟩
  have hs : prefixSum u y j.val ≤ prefixSum σ.val y j.val := by
    have ha := hmax τ
    unfold objective at ha
    rw [←add_sum_erase _ _ j.property,←add_sum_erase _ (prefixSum σ.val y) j.property] at ha
    have hrest : ∑ l ∈ (free I p r).erase j.val, prefixSum τ.val y l =
        ∑ l ∈ (free I p r).erase j.val, prefixSum σ.val y l := by
      apply sum_congr rfl
      intro l hl
      rw [prefixSum,prefixSum,he l (mem_erase.mp hl).1]
    rw [hrest] at ha
    exact le_of_add_le_add_right ha
  have hswap : pos u y k = pos σ.val y j.val := by
    rw [pos,pos,dif_pos hk',dif_pos hlt]
    congr 1
    apply u.injective
    rw [Equiv.apply_symm_apply]
    have hr : finRotate n (σ.val i) = (⟨j.val,hlt⟩ : Fin n) := by
      apply Fin.ext
      rw [rot_val,Nat.mod_eq_of_lt hstep,hi,hk]
    change _ = Equiv.swap (σ.val i) (finRotate n (σ.val i))
      (σ.val (σ.val.symm ⟨j.val,hlt⟩))
    rw [hr,Equiv.apply_symm_apply σ.val ⟨j.val,hlt⟩,Equiv.swap_apply_right]
    exact Fin.ext hi.symm
  have same : prefixSum σ.val y k = prefixSum u y k := by
    rw [prefixSum,prefixSum,he k (by omega)]
  rw [←hk,prefix_next _ _ _ hk',prefix_next _ _ _ hk',hswap,same] at hs
  exact sub_nonneg.mpr (le_of_add_le_add_left hs)

theorem sort_exists (hm : matroid I) (hp : Promised I p) (r : Order n) (y : Score n) :
    ∃ σ : Admissible I p r, ∀ j, 0 ≤ gaps σ y j := by
  have h : (univ : Finset (Admissible I p r)).Nonempty :=
    ⟨BitsDraw.ref I p r,mem_univ _⟩
  obtain ⟨σ,_,hσ⟩ := univ.exists_max_image (objective y) h
  exact ⟨σ,sort_gap hm hp σ y (fun τ => hσ τ (mem_univ τ))⟩

theorem cover (hm : matroid I) (hp : Promised I p) (τ : Admissible I p r) :
    body τ = ⋃ σ : Admissible I p r, cell σ τ := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨σ,hσ⟩ := sort_exists hm hp r (score τ x)
    refine ⟨σ,hx,?_⟩
    rw [coordinates hm hp]
    exact hσ
  · rintro ⟨σ,hσ⟩
    exact hσ.1

end Polar
end
end BasisSampling.Program
