import ClassOrder

/-! Any further tight cut in a compatible order would either
reverse two distinct classes or split one class. Both are impossible. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

lemma equal_size (σ τ : Order n) (k : ℕ) :
    (pre σ k).card = (pre τ k).card := by
  refine card_bij (fun i _ => τ.symm (σ i)) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro i _ j _ h
    exact σ.injective (τ.symm.injective h)
  · intro b hb
    exact ⟨σ.symm (τ b),by simpa using hb,by simp⟩

lemma reversed {σ τ : Order n} {k : ℕ} (h : pre σ k ≠ pre τ k) :
    ∃ i j, i ∈ pre σ k ∧ j ∉ pre σ k ∧ i ∉ pre τ k ∧ j ∈ pre τ k := by
  have hn : ¬pre σ k ⊆ pre τ k :=
    fun e => h (eq_of_subset_of_card_le e (equal_size σ τ k).ge)
  have hn' : ¬pre τ k ⊆ pre σ k :=
    fun e => h (eq_of_subset_of_card_le e (equal_size σ τ k).le).symm
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hn'
  exact ⟨i,j,hi,hj',hi',hj⟩

theorem maximal_order (hm : matroid I) (hp : Promised I p) :
    MaxChain I p (chainOrder I p) := by
  intro σ hs k hk
  let r := chainOrder I p
  obtain ⟨hk',hz⟩ := mem_filter.mp hk
  suffices he : pre σ k = pre r k from mem_filter.mpr ⟨hk',he ▸ hz⟩
  by_contra he
  obtain ⟨i,j,hi,hj,hi',hj'⟩ := reversed he
  have hji : key I p j ≤ key I p i := increasing (Fin.le_def.mpr
    ((mem_pre.mp hj').trans_le (le_of_not_gt (mt mem_pre.mpr hi'))).le)
  rcases hji.eq_or_lt with heq|hlt
  · apply hj
    apply (tight_iff hm hp _).mp hz i hi
    rw [←eq_key.mp heq]
    exact req_self I p j
  · obtain ⟨l,hl,hjl,hil⟩ := separating_prefix hm hp hlt
    rw [←hs l hl] at hjl hil
    have h₁ := mem_pre.mp hjl
    have h₂ := le_of_not_gt (mt mem_pre.mpr hil)
    exact hj (mem_pre.mpr ((h₁.trans_le h₂).trans (mem_pre.mp hi)))

end Polar
end
end BasisSampling.Program
