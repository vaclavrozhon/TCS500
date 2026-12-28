import RunPath

/-! Three programs remain. The first is a polynomial-time update on
bit prefixes. The other two run only on the rare branch. The order,
frame, grid size and rules are fixed by the oracle and input. -/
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
open AtlasA BitsDraw Rare _root_.BasisSampling.Program.Stream
variable {k a b : ℕ} {Q R S : Type}

def Tasks (F : Block 3 Q) (U : Block 3 R) (P : Block 3 S) (k a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (hn : 0 < n) (hm : matroid I)
    (hp : Promised I p) (r : Order n) (hr : MaxChain I p r) :=
  let τ := ref I p r
  let c := condition hm (independence_ok I) τ
  let hc := conditioned hn hm (independence_ok I) hp hr τ
  let z := counted hm hp hr τ c hc.1 hc.2.1
  let x := encode p
  let e := enumeration I p r
  (∃ h : widthOf p (dimension I p r) ≤ capacity k x.length,
    Advances F (runPath hm (independence_ok I) τ c e h) a b) ∧
  ∃ (xs : List (Admissible I p r)) (hu : xs.Nodup) (hall : ∀ i, i ∈ xs),
    let t := z.table hm hp hr (precise x) xs hu hall
    ∃ (y : Bits) (v : Bool) (s d : ℕ),
      Exec U (ask I) (buffer x false []) (state y v t.bits []) s ∧
      Decoder P (ask I) t y v d ∧ Scale (x.length+2) K s ∧ Scale (x.length+2) K d

theorem reduce_to_three [Fintype Q] [Fintype R] [Fintype S]
    (F : Block 3 Q) (U : Block 3 R) (P : Block 3 S) (k a b K : ℕ)
    (h : ∀ n (hn : 0 < n) (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p),
      Tasks F U P k a b K I p hn hm hp (orderOf (independence I) p)
        (order_maximal hn hm (independence_ok I) hp)) :
    Atlas500.GroupC.TCS2861 := by
  obtain ⟨V,hV,H,A,B,hAB⟩ := boot_draw F k a b
  apply Polar.reduce_to_executions (BitsDraw.sample H F) U P A B K
  intro n hn I p hm hp
  have ho := independence_ok I
  have ht := h n hn I p hm hp
  have he : Tasks F U P k a b K I p hn hm hp (chainOrder I p) (maximal_order hm hp) := by
    have change_order (r t : Order n) (hr : MaxChain I p r) (ht' : MaxChain I p t)
        (he : r = t) : Tasks F U P k a b K I p hn hm hp r hr →
          Tasks F U P k a b K I p hn hm hp t ht' := by
      subst t
      exact id
    exact change_order _ _ _ _ (order_eq hn hm ho hp) ht
  let r := chainOrder I p
  let τ := ref I p r
  let hr := maximal_order hm hp
  let c := condition hm ho τ
  let e := enumeration I p r
  have hc := conditioned hn hm ho hp hr τ
  let G := explicitRule hm ho hp τ c hc.1 e
  obtain ⟨⟨hw,hf⟩,xs,hu,hall,hh⟩ := he
  refine ⟨c,hc.1,hc.2.1,xs,hu,hall,?_,hh⟩
  have hdraw := hAB G.plan hw G.work_le
    (plan_unread hm ho hp τ c hc.1 e)
    (runPath_advance hm ho hp τ c hc.1 e hw hf)
  rw [G.plan_law hm hp hr hc.1 hc.2.1] at hdraw
  exact hdraw
end
end BasisSampling.Program.Minimize
