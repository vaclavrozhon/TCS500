import ExpectedAccount
import IntegerDraw

/-! Running the verified bit generator for one digit per coordinate.
The deterministic continuation may depend on the entire prefix and
on the newly generated bits. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
variable {n k : ℕ} {α Q R : Type} {z : Test} {O : Oracle} {P : Block 3 Q} {U : Block 3 R}

abbrev Digits (n : ℕ) := Fin (2^n) ≃ Grid n 2
def coded (e : Digits n) (f : Grid n 2 → ℝ) (i : ℕ) :=
  if h : i < 2^n then f (e ⟨i,h⟩) else 0
def rollCost (n : ℕ) := 2*(2*(n:ℝ)+1)

lemma coded_price (z : Test) (e : Digits n) (f : Grid n 2 → ℝ) :
    price z n (coded e f) = rollCost n * fee z + mean f := by
  have he : ∑ i ∈ range (2^n), coded e f i = ∑ r, f r := by
    rw [←Fin.sum_univ_eq_sum_range]
    refine Eq.trans ?_ (Equiv.sum_comp e f)
    exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt
  simp only [price,rollCost,mean,Nat.cast_ofNat,he]

lemma roll_grid (e : Digits n) (y : Bits) (v : Bool) (C : Entry 3)
    (f : Grid n 2 → ℝ) (hf : ∀ r, 0 ≤ f r)
    (h : ∀ j : Fin (2^n),
      Flow P O z (point (state y v 0 (word n j.val [])) (f (e j))) C) :
    Flow (seqBlock roll P) O z (point (state y v n []) (rollCost n * fee z + mean f)) C := by
  let T : Entry 3 := fun a c => Flow P O z (point a c) C
  have hv : accept T y v n [] (coded e f) := by
    intro i hi
    rw [coded,dif_pos hi]
    exact ⟨hf _,h ⟨i,hi⟩⟩
  have hp : Flow P O z T C := Flow.collect fun _ _ h => h
  rw [←coded_price z e f]
  exact (roll_rule hv).seq hp

structure Layout (n : ℕ) where
  digits : Digits n
  payload : ∀ k, Prefix n k → Bits
  reply : ∀ k, Prefix n k → Bool

def Layout.live (L : Layout n) (i : Prefix n k) : Store 3 :=
  state (L.payload k i) (L.reply k i) n []
def Layout.read (L : Layout n) (i : Prefix n k) (j : Fin (2^n)) : Store 3 :=
  state (L.payload k i) (L.reply k i) 0 (word n j.val [])

def Ended (t : Plan n α) (L : Layout n) (out : α → Store 3 → Prop)
    (k : ℕ) (i : Prefix n k) (u : Store 3) : Prop :=
  match t.probe i with
  | none => u = L.live i
  | some a => u.regs 3 = [] ∧ out a u

def Refinement (P : Block 3 Q) (O : Oracle) (t : Plan n α) (L : Layout n)
    (out : α → Store 3 → Prop) (m d : ℕ) (a : ℝ) :=
  ∀ k (i : Prefix n k), t.probe i = none → ∀ j : Fin (2^n),
  ∃ (u : Store 3) (s : ℕ), Exec P O (L.read i j) u s ∧
    Ended t L out (k+1) (child i (L.digits j)) u ∧
    rollCost n + 2*s + 2 ≤ a*stagePrice m d k

end Stream
end
end BasisSampling.Program
