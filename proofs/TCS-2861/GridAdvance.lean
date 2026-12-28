import BootDraw

/-! A specification referring only to the sequential evaluator on a
finite grid. It asks for actual executions of a single deterministic
controller after one fresh bit per coordinate. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {m n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}

def Status (L : Layout m) {k : ℕ} (x : Prefix m k) (s : Store 3) :
    Option (Admissible I p r) → Prop
  | none => s = L.live x
  | some i => ∃ v, s = ready i.val v

def Advances (F : Block 3 Q) (w : ∀ k, Prefix m k → Option (Admissible I p r))
    (a b : ℕ) :=
  ∃ L : Layout m, L.live (k:=0) (Plan.start m) = state (encode p) false m [] ∧
    ∀ k (i : Prefix m k), w k i = none → ∀ j : Fin (2^m),
    ∃ (s : Store 3) (t : ℕ), Exec F (ask I) (L.read i j) s t ∧
      Status L (k:=k+1) (child i (L.digits j)) s (w (k+1) (child i (L.digits j))) ∧
      2*(2*m+1) + 2*t + 2 ≤ poly a b ((encode p).length+k)

lemma status_done (L : Layout m) {k : ℕ} (x : Prefix m k) (s : Store 3)
    (t : Plan m (Admissible I p r)) (hs : Status L x s (t.probe x)) :
    Ended t L finished k x s := by
  unfold Ended
  cases h : t.probe x with
  | none => rw [h] at hs; exact hs
  | some i =>
    rw [h] at hs
    obtain ⟨v,rfl⟩ := hs
    exact ⟨rfl,v,rfl⟩

lemma suffices_advance {F : Block 3 Q} {a b : ℕ}
    (t : Plan m (Admissible I p r))
    (w : ∀ k, Prefix m k → Option (Admissible I p r))
    (hw : ∀ k (i : Prefix m k), t.probe i = w k i)
    (h : Advances F w a b) : Continues F t a b := by
  obtain ⟨L,hL,hF⟩ := h
  refine ⟨L,hL,?_⟩
  intro k i hi j
  rw [hw] at hi
  obtain ⟨s,v,he,hs,hv⟩ := hF k i hi j
  refine ⟨s,v,he,?_,?_⟩
  · apply status_done
    exact (congrArg (Status L (k:=k+1) (child i (L.digits j)) s)
      (hw (k+1) (child i (L.digits j)))).mpr hs
  · unfold rollCost stagePrice
    unfold poly at hv
    exact_mod_cast hv
end Stream
end
end BasisSampling.Program
