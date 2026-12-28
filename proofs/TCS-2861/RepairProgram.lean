import RepairCounts

/-! Sufficient deterministic specifications for the rare branch. The
decoder either restores the initial trial state or returns a ready mask
sequence. Both the unbounded retry loop and its clock are proved here. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Rare
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {Q R S : Type}

def Installed (U : Block 3 R) (P : Block 3 Q) (O : Oracle) (x : Bits)
    {ν : Admissible I p r → ℝ} (t : Table ν) (cost : ℝ) :=
  ∃ (y : Bits) (b : Bool) (s d : ℕ),
    Exec U O (buffer x false []) (state y b t.bits []) s ∧
    Decoder P O t y b d ∧ 2*s + drawCost t.bits d ≤ cost

def Data (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n)
    (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r) :=
  ∃ (c : Chain I p r) (xs : List (Admissible I p r)) (hu : xs.Nodup)
    (hall : ∀ i, i ∈ xs),
    let x := encode p
    let q := precise x
    Draw A (ask I) x false (c.approx q) (poly a b x.length) ∧
    Installed U P (ask I) x (c.table hm hp hr q xs hu hall) (costly a b K x.length)

theorem data_branches {A : Block 3 S} {U : Block 3 R} {P : Block 3 Q}
    {a b K : ℕ} {hm : matroid I} {hp : Promised I p} {hr : MaxChain I p r}
    (h : Data A U P a b K I p r hm hp hr) :
    Branches A (sample U P) a b K I p r := by
  obtain ⟨c,xs,hu,hall,h⟩ := h
  obtain ⟨ha,y,z,s,d,hU,hP,hc⟩ := h
  exact ⟨c.W,c.φ,initial,c.flow,c.cut,init_law I p r,ha,
    sample_table (c.repair_law hm hp hr _) hU hP hc⟩

theorem reduce_to_data [Fintype Q] [Fintype R] [Fintype S]
    (A : Block 3 S) (U : Block 3 R) (P : Block 3 Q) (a b K : ℕ)
    (h : ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ)
      (hm : matroid I) (hp : Promised I p),
      ∃ (r : Order n) (hr : MaxChain I p r), Data A U P a b K I p r hm hp hr) :
    Atlas500.GroupC.TCS2861 := by
  apply reduce_to_branches A (sample U P) a b K
  intro n hn I p hm hp
  obtain ⟨r,hr,hg⟩ := h n hn I p hm hp
  exact ⟨r,hr,data_branches hg⟩

end BitsDraw
end
end BasisSampling.Program
