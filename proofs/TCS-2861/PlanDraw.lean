import ExpectedClock

/-! The ordinary branch can be supplied by two deterministic
routines, one for initialization and one for reading a new digit
per coordinate. No sampling or expected-cost assumption on those
routines is used. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Rare
variable {n m : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q R : Type} {P : Block 3 Q} {U : Block 3 R}

def finished (i : Admissible I p r) (s : Store 3) : Prop :=
  ∃ b, s = Pass.ready i.val b

def Evaluates (U : Block 3 R) (P : Block 3 Q) (t : Plan m (Admissible I p r))
    (a b : ℕ) :=
  let x := encode p
  ∃ (L : Layout m) (v : Store 3) (s : ℕ),
    Exec U (ask I) (buffer x false []) v s ∧ s ≤ poly a b x.length ∧
    Ended t L finished 0 (start m) v ∧
    Refinement P (ask I) t L finished x.length (b+1) ((a:ℝ)+1)

theorem ordinary_draw (a b : ℕ) : ∃ A B, ∀ {n m : ℕ} {I : Subsets n → Prop}
    {p : Fin n → ℚ} {r : Order n} (t : Plan m (Admissible I p r)),
    t.threshold ≤ work (encode p).length → Evaluates U P t a b →
    Draw (sample U P) (ask I) (encode p) false t.chance (poly A B (encode p).length) := by
  obtain ⟨A,B,hAB⟩ := price_uniform a b
  refine ⟨A,B,?_⟩
  intro n m I p r t ht h
  obtain ⟨L,v,s,hu,hs,hv,hp⟩ := h
  intro z f hf
  let g (i : Admissible I p r) := f i.val
  have hc : ∀ i y, finished i y → masksOut f y (g i) := by
    rintro i _ ⟨b,rfl⟩
    exact ⟨i.val,b,rfl,rfl⟩
  have hh := sample_tree (z:=z) (g:=g) (by positivity) (fun i => hf i.val) hc hu hv hp
  apply hh.increase
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hAB t _ s ht hs) (fee_nonneg z)) _

end Stream
end
end BasisSampling.Program
