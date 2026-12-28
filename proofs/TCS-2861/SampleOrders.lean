import OracleGreedy
/-! It now suffices to generate an order. The deterministic oracle pass,
the pushforward of the order law, and the extra running time are proved
here once and for all, uniformly in the input. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
  {Q : Type} [Fintype Q] {P : Block 3 Q}

def orderLaw (I : Subsets n → Prop) (p : Fin n → ℚ) (r σ : Order n) :=
  weight I p r σ / ∑ τ, weight I p r τ

lemma law_orders (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :
    law (orderLaw I p r) := by
  have he := partition_pos hm hp hr
  constructor
  · intro σ
    exact div_nonneg (weight_nonneg hm hp hr σ) he.le
  · unfold orderLaw
    rw [← sum_div,div_self he.ne']

def masksOut (f : Order n → ℝ) : Entry 3 :=
  fun s c => ∃ σ b, s = Pass.ready σ b ∧ c = f σ

def Samples (P : Block 3 Q) (O : Oracle) (x : Bits) (μ : Order n → ℝ) (price : ℝ) :=
  ∀ (z : Test) (f : Order n → ℝ), (∀ σ, 0 ≤ f σ) →
    Flow P O z (point (init 3 x) (price * fee z + ∑ σ, μ σ * f σ)) (masksOut f)

def rest (I : Subsets n → Prop) (z : Test) (σ : Order n) : ℝ :=
  2 * Pass.steps n * fee z + (fee z + prize (setBits (chosen I σ)) z)

lemma rest_nonneg (I : Subsets n → Prop) (z : Test) (σ : Order n) : 0 ≤ rest I z σ := by
  unfold rest
  have := fee_nonneg z
  have := prize_nonneg (setBits (chosen I σ)) z
  positivity

lemma finish_greedy (hm : matroid I) (z : Test) :
    Flow Pass.greedy (ask I) z (masksOut (rest I z)) (haltAt z) := by
  apply Flow.collect
  rintro _ _ ⟨σ,b,rfl,rfl⟩
  obtain ⟨c,h⟩ := Pass.greedy_exec hm σ b
  apply h.post (add_nonneg (fee_nonneg z) (prize_nonneg _ z))
  simp [haltAt,Pass.four]

def overhead (n : ℕ) := 2 * Pass.steps n + 1

lemma expected_rest (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (price : ℝ) (z : Test) :
    price * fee z + ∑ σ, orderLaw I p r σ * rest I z σ =
      target (price + overhead n) (output I p r) z := by
  cases z with
  | none =>
    simp only [rest,fee,prize,target,mul_one,add_zero,← sum_mul,
      (law_orders hm hp hr).2,one_mul]
    simp [overhead]
  | some y =>
    simp only [rest,fee,prize,target,mul_zero,zero_add]
    unfold wordMass
    have e := push I p r (fun S => if setBits S = y then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at e
    rw [e]
    simp only [orderLaw,mul_ite,mul_one,mul_zero,sum_div,ite_div,zero_div]

def sampler (P : Block 3 Q) := close (seqBlock P Pass.greedy)

theorem sampler_correct (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    {price : ℝ} (h : Samples P (ask I) (encode p) (orderLaw I p r) price) :
    cost (runs (compile (sampler P)) I p) (price + overhead n) ∧
    Dominated (runs (compile (sampler P)) I p) (output I p r) := by
  apply compile_correct (P := sampler P) (O := ask I) (x := encode p)
  intro z
  have g := (h z (rest I z) (rest_nonneg I z)).seq (finish_greedy hm z)
  rw [← expected_rest hm hp hr price z]
  exact g.close ⟨rfl,rfl⟩

lemma enlarge (a b n L : ℕ) :
    poly a b (n+L) + overhead n ≤ poly (a+10) (b+1) (n+L) := by
  let m := n+L+1
  have hm : 1 ≤ m := by unfold m; omega
  have h₁ : m^(b+1) ≤ m^(b+1+1) := Nat.pow_le_pow_right hm (by omega)
  have h₂ : (n+1)^2 ≤ m^(b+1+1) :=
    (Nat.pow_le_pow_left (show n+1 ≤ m by unfold m; omega) 2).trans
      (Nat.pow_le_pow_right hm (by omega))
  have h₃ : overhead n ≤ 10*(n+1)^2 := by unfold overhead Pass.steps; nlinarith
  unfold poly
  change (a+1)*m^(b+1)+overhead n ≤ (a+10+1)*m^(b+1+1)
  nlinarith [Nat.mul_le_mul_left (a+1) h₁]

theorem reduce_to_orders (P : Block 3 Q) (a b : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
      matroid I → Promised I p →
      ∃ r, MaxChain I p r ∧ Samples P (ask I) (encode p) (orderLaw I p r)
        (poly a b (n+(encode p).length))) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_machine (M := compile (sampler P)) (a := a+10) (b := b+1)
  intro n hn I p hm hp
  obtain ⟨r,hr,hP⟩ := h n hn I p hm hp
  obtain ⟨hc,hd⟩ := sampler_correct hm hp hr hP
  refine ⟨fun t => (hc t).trans ?_,r,hr,hd⟩
  exact_mod_cast enlarge a b n (encode p).length

end
end BasisSampling.Program
