import SingleWord

/-! A single transformation handles both parts of the rare branch.
The first bit distinguishes a request for the width from a trial.
This also covers a table of total mass one, whose trials have no bits. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
open Polar

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {Q : Type}
    {ν : Admissible I p r → ℝ} {a b k : ℕ}

def tag (b : Bool) : Atomic 3 := fun _ _ _ => (![.keep,.push b,.keep,.keep],.wait)
def beginRare (T : Block 3 Q) := seqBlock (atom (tag false)) T
def tryRare (T : Block 3 Q) := seqBlock joinRows (seqBlock (atom (tag true)) T)

lemma tag_exec (O : Oracle) (x : Bits) (b : Bool) :
    Exec (atom (tag b)) O (buffer x false []) (buffer (b::x) false []) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

def decode (t : Table ν) (i : ℕ) :=
  if i < t.size then some (t.select i) else none

def OnTrial (T : Block 3 Q) (t : Table ν) (k : ℕ) :=
  let x := encode p
  let L := x.length + 2
  (∃ s, Exec T (ask I) (buffer (false::x) false []) (state x false t.bits []) s ∧ Scale L k s) ∧
  ∀ i : Fin (2^t.bits), ∃ (s : Store 3) (v : ℕ),
    Exec T (ask I) (buffer (true::(x ++ bitRow (fresh t.bits i))) false []) s v ∧
      Returns x t.bits s (decode t i.val) ∧ Scale L k v

set_option maxRecDepth 3000 in
lemma cost_rare (L W k : ℕ) (hw : Scale (L+2) 624 W) :
    Scale (L+2) (max k 630 + 2) (joinTime L W + (1 + 2^(k*(L+2)^2))) := by
  have hL : 1 ≤ L+2 := by omega
  have hl : Scale (L+2) 1 L := (Scale.self hL).weaken (by omega)
  have hj₀ := ((Scale.small hL 4).mul (hl.add hL hw)).add hL (Scale.small hL 4)
  have hj : Scale (L+2) 630 (joinTime L W) := hj₀.mono (by decide)
  have hc : Scale (L+2) (max k 630 + 1) (1 + 2^(k*(L+2)^2)) :=
    (Scale.one.add hL (Scale.expo (le_refl (k*(L+2)^2)))).mono (by omega)
  exact (hj.add hL hc).mono (by omega)
end Stream
end
end BasisSampling.Program
