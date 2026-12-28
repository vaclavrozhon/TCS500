import Clocks
/-! Reduction to realizing the specified permutation law in the oracle bit model. -/
open Atlas500.GroupC Finset
namespace BasisSampling
noncomputable section
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ}
open AtlasA

def encode (p : Fin n → ℚ) : Bits :=
  codeNat n ++ (List.ofFn fun i => ratBits (p i)).flatten

open scoped Classical in
def ask (I : Subsets n → Prop) (s : Bits) : Bool :=
  decide (∃ S, s = setBits S ∧ I S)

def runs (M : OracleTM) (I : Subsets n → Prop) (p : Fin n → ℚ) : Traces :=
  fun t r => oRun M (ask I) t r (oStart M (encode p))

/-- The outstanding implementation requirement. Its finite-time condition
is just an upper bound on the mass of each string. -/
def Implements (M : OracleTM) (a b : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
    matroid I → Promised I p →
    cost (runs M I p) (poly a b (n+(encode p).length)) ∧
    ∃ r, MaxChain I p r ∧ Dominated (runs M I p) (output I p r)

theorem reduce_to_machine {M : OracleTM} {a b : ℕ} (h : Implements M a b) :
    Atlas500.GroupC.TCS2861 := by
  classical
  refine ⟨M,a,b,?_⟩
  intro n hn I p hm
  dsimp only
  intro hp
  have hp' : Promised I p := hp
  obtain ⟨ht,r,hc,hd⟩ := h n hn I p hm hp'
  have he := exact_clock ht hd (output_law hm hp' hc)
  refine ⟨ht,all_returns hd (output_support hm p r),?_,?_⟩
  · change ∀ i, marg (prob (n := n) (runs M I p)) i = p i
    rw [he]
    exact marginals hm hp' hc
  · change WNR p (prob (runs M I p))
    rw [he]
    exact regression hm hp' hc
end
end BasisSampling
