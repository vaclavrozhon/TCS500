import TrialRun

/-! Reduction to two uniform transformations on single words.
In particular there are no random instructions or externally
supplied data left in either of their specifications. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
variable {d m : ℕ}
open BitsDraw Rare _root_.BasisSampling.Program.Stream
variable {k a b : ℕ} {Q R S : Type}

def WordTasks (F : Block 3 Q) (T : Block 3 R) (k a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hn : 0 < n) (hm : matroid I)
    (hp : Promised I p) (r : Order n) (hr : MaxChain I p r) :=
  let τ := ref I p r
  let c := condition hm (independence_ok I) τ
  let hc := conditioned hn hm (independence_ok I) hp hr τ
  let z := counted hm hp hr τ c hc.1 hc.2.1
  let x := encode p
  let e := enumeration I p r
  (∀ h : widthOf p (dimension I p r) ≤ capacity k x.length,
    OnWord F (runPath hm (independence_ok I) τ c e h) a b) ∧
  ∃ (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    OnTrial T (z.table hm hp hr (precise x) xs hu hall) K

theorem reduce_to_words [Fintype Q] [Fintype R]
    (F : Block 3 Q) (T : Block 3 R) (k a b K : ℕ) (hk : Holds k)
    (h : ∀ n (hn : 0 < n) (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p),
      WordTasks F T k a b K I p hn hm hp (orderOf (independence I) p)
        (order_maximal hn hm (independence_ok I) hp)) :
    Atlas500.GroupC.TCS2861 := by
  obtain ⟨A,B,hAB⟩ := word_advance F k a b
  apply reduce_to_three (seqBlock joinRows F) (beginRare T) (tryRare T) k A B (max K 630+2)
  intro n hn I p hm hp
  let ho := independence_ok I
  let r := orderOf (independence I) p
  let τ := ref I p r
  let hr := order_maximal hn hm ho hp
  let c := condition hm ho τ
  let e := enumeration I p r
  have hc := conditioned hn hm ho hp hr τ
  let G := explicitRule hm ho hp τ c hc.1 e
  have hw := room hk G.work_le
  obtain ⟨hf,xs,hu,hall,hh⟩ := h n hn I p hm hp
  obtain ⟨s,d,hs,hd,h₁,h₂⟩ := run_trial hh (trial_size τ c hm hp hr hc.1 hc.2.1 xs hu hall)
  exact ⟨⟨hw,hAB _ (hf hw)⟩,xs,hu,hall,encode p,false,s,d,hs,hd,h₁,h₂⟩
end
end BasisSampling.Program.Minimize
