import BootCost

/-! The ordinary branch now needs only a deterministic program
that advances a prefix after the next random digits have arrived. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {k n m : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q : Type}

def Continues (F : Block 3 Q) (t : Plan m (Admissible I p r)) (a b : ℕ) :=
  ∃ L : Layout m, L.live (k:=0) (Plan.start m) = state (encode p) false m [] ∧
    Refinement F (ask I) t L finished (encode p).length (b+1) ((a:ℝ)+1)

theorem boot_draw (F : Block 3 Q) (k a b : ℕ) : ∃ (R : Type) (_ : Fintype R)
    (H : Block 3 R) (A B : ℕ), ∀ {n m : ℕ} {I : Subsets n → Prop}
    {p : Fin n → ℚ} {r : Order n} (t : Plan m (Admissible I p r))
    (h : m ≤ capacity k (encode p).length),
    t.threshold ≤ work (encode p).length → t.probe (Plan.start m) = none →
    Continues F (t.reserve h) a b →
    Draw (sample H F) (ask I) (encode p) false t.chance (poly A B (encode p).length) := by
  obtain ⟨R,hR,H,hH⟩ := boot k
  obtain ⟨A,B,hAB⟩ := reserved_cost k a b
  refine ⟨R,hR,H,A,B,?_⟩
  intro n m I p r t h ht he hc
  obtain ⟨L,hL,hF⟩ := hc
  have hv : Ended (t.reserve h) L finished 0 (Plan.start _)
      (state (encode p) false (capacity k (encode p).length) []) := by
    rw [Ended,bare he h]
    exact hL.symm
  rw [←reserve_law t h]
  intro z f hf
  let g (i : Admissible I p r) := f i.val
  have hg : ∀ i y, finished i y → masksOut f y (g i) := by
    rintro i _ ⟨b,rfl⟩
    exact ⟨i.val,b,rfl,rfl⟩
  have hh := sample_tree (z:=z) (g:=g) (by positivity) (fun i => hf i.val) hg
    (hH (ask I) (encode p)) hv hF
  apply hh.increase
  exact add_le_add_left (mul_le_mul_of_nonneg_right (hAB t _ h ht) (fee_nonneg z)) _
end Stream
end
end BasisSampling.Program
