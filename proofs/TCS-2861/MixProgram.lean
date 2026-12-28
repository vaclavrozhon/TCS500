import RareCoin

/-! Composition of the exact coin with two continuation bounds. The
ordinary branch and the correction branch need only satisfy specifications
on their own input. The cost of the second branch is discounted. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
open scoped Classical

variable {k n : ℕ} {O : Oracle} {Q R : Type} {z : Test} {A : Entry k} {a : Store k}

lemma Flow.increase {P : Block k Q} {c d : ℝ} (h : Flow P O z (point a c) A)
    (hcd : c ≤ d) : Flow P O z (point a d) A := by
  obtain ⟨J,g,hJ⟩ := h
  let K : Account k Q := fun q a t => ∃ v, J q a v ∧ v ≤ t
  refine ⟨K,?_,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨c,g _ _ ⟨rfl,rfl⟩,hcd⟩
  · rintro q a c ⟨v,hv,he⟩
    obtain ⟨hn,w,hw,hp⟩ := hJ q a v hv
    refine ⟨hn.trans he,w,?_,hp.trans he⟩
    intro b
    specialize hw b
    unfold after at hw ⊢
    cases e : (P.step q (view a) a.reply b).1 <;> rw [e] at hw
    · exact hw
    · exact ⟨_,hw,le_rfl⟩

namespace Rare
open Walk

variable {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {P : Block 3 Q} {T : Block 3 R}

def spend {α : Type} [Fintype α] (z : Test) (c : ℝ) (ν f : α → ℝ) : ℝ :=
  c * fee z + ∑ σ, ν σ * f σ

lemma spend_nonneg {α : Type} [Fintype α] {c : ℝ} (hc : 0 ≤ c)
    {ν f : α → ℝ} (h : law ν) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ spend z c ν f :=
  add_nonneg (mul_nonneg hc (fee_nonneg z)) (sum_nonneg fun i _ => mul_nonneg (h.1 i) (hf i))

def total (q : ℕ) (c d : ℝ) : ℝ := 2 * (2*(q:ℝ)+3) + mix q c d

lemma due_eq {α : Type} [Fintype α] (z : Test) (q : ℕ) (c d : ℝ) (μ ν ρ f : α → ℝ)
    (he : ∀ i, (1-dyad q)*ν i + dyad q*ρ i = μ i) :
    due z (spend z c ν f) (spend z d ρ f) q = spend z (total q c d) μ f := by
  have hh : ∑ i, μ i * f i =
      (1-dyad q)*(∑ i, ν i * f i) + dyad q*(∑ i, ρ i * f i) := by
    simp_rw [←he,add_mul,mul_assoc]
    rw [sum_add_distrib,mul_sum,mul_sum]
  unfold due spend total mix
  rw [hh]
  ring

def Draw (P : Block 3 Q) (O : Oracle) (y : Bits) (b : Bool)
    (ν : Admissible I p r → ℝ) (c : ℝ) :=
  ∀ (z : Test) (f : Order n → ℝ), (∀ σ, 0 ≤ f σ) →
    Program.Flow P O z (point (buffer y b []) (spend z c ν (fun σ => f σ.val))) (masksOut f)

theorem exact_branches {x y : Bits} {b : Bool} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    {ν ρ : Admissible I p r → ℝ} (hn : law ν) (hr : law ρ)
    (he : ∀ σ, (1-dyad x.length)*ν σ + dyad x.length*ρ σ = stationary I p r σ)
    (h : Draw P O y b ν c) (g : Draw T O y b ρ d)
    (z : Test) (f : Order n → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    Program.Flow (select P T) O z (point (buffer y b x)
      (spend z (total x.length c d) (orderLaw I p r) f)) (masksOut f) := by
  have h' := select_rule x (spend_nonneg hc hn (fun σ => hf σ.val))
    (spend_nonneg hd hr (fun σ => hf σ.val)) (h z f hf) (g z f hf)
  rw [due_eq z x.length c d (stationary I p r) ν ρ _ he] at h'
  unfold spend at h' ⊢
  rw [ignore_forbidden I p r f] at h'
  exact h'

theorem exact_walk {S : Type} {L : Block 3 S} {x y : Bits} {b : Bool} {c d e : ℝ}
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {W : Admissible I p r → Admissible I p r → ℝ} {φ : ℝ}
    (hw : Walk.Flow (stationary I p r) W φ) (hφ : (inverseGap p : ℝ)⁻¹ ≤ φ)
    {v : Admissible I p r → ℝ} (hv : law v)
    {s : ℕ} (start : Exec L (ask I) (init 3 (encode p)) (buffer y b x) s)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 2*s + total x.length c d ≤ e)
    (h : Draw P (ask I) y b (iterate (stationary I p r) W v (stepsNeeded p x.length)) c)
    (g : Draw T (ask I) y b (residual (stationary I p r)
      (iterate (stationary I p r) W v (stepsNeeded p x.length)) (dyad x.length)) d) :
    Samples (seqBlock L (select P T)) (ask I) (encode p) (orderLaw I p r) e := by
  intro z f hf
  obtain ⟨_,hρ,hid⟩ := order_correction hm hp hr hw hφ hv x.length
  have hs := exact_branches hc hd (iter_law hw hv _) hρ hid h g z f hf
  have ht : 0 ≤ total x.length c d := by
    have := sub_nonneg.mpr (dyad_le x.length)
    have := dyad_pos x.length
    unfold total mix
    positivity
  apply ((start z _ (spend_nonneg ht (law_orders hm hp hr) hf)).seq hs).increase
  unfold spend
  linarith only [mul_le_mul_of_nonneg_right he (fee_nonneg z)]

end Rare
end
end BasisSampling.Program
