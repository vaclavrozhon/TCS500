import JoinCost

/-! A single deterministic transformation starts with a word on
stack one. The word consists of the instance and its random history.
It either returns the next request or the order for the greedy pass. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

variable {m n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}

def Returns (x : Bits) (m : ℕ) (s : Store 3) : Option (Admissible I p r) → Prop
  | none => s = state x false m []
  | some i => ∃ v, s = ready i.val v

def OnWord (T : Block 3 Q) (w : ∀ k, Prefix m k → Option (Admissible I p r))
    (a b : ℕ) :=
  ∀ k (i : Prefix m (k+1)), ∃ (s : Store 3) (t : ℕ),
    let y := saved (encode p) i
    Exec T (ask I) (buffer y false []) s t ∧
      Returns y m s (w (k+1) i) ∧ t ≤ poly a b ((encode p).length+k+1)

lemma returns_status {k : ℕ} (y : Bits) (i : Prefix m k) (s : Store 3)
    {z : Option (Admissible I p r)} (hz : Returns (saved y i) m s z) :
    Status (memory y m) i s z := by
  cases z <;> exact hz

theorem word_advance (T : Block 3 Q) (l a b : ℕ) : ∃ A B, ∀ {n : ℕ}
    {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    (w : ∀ k, Prefix (capacity l (encode p).length) k → Option (Admissible I p r)),
    OnWord T w a b → Advances (seqBlock joinRows T) w A B := by
  obtain ⟨A,B,hAB⟩ := (stage_poly l a b).majorant
  refine ⟨A,B,?_⟩
  intro n I p r w hw
  let m := capacity l (encode p).length
  refine ⟨memory (encode p) m,memory_start _ _,?_⟩
  intro k i _ j
  let v : Prefix m (k+1) := child i (fresh m j)
  obtain ⟨s,t,he,hs,ht⟩ := hw k v
  refine ⟨s,_,(join_saved (ask I) (encode p) i j).then_do he,
    returns_status (k:=k+1) (encode p) v s hs,?_⟩
  exact (stage_cost (encode p) i ht).trans (hAB _)
end Stream
end
end BasisSampling.Program
