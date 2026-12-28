import GridComparison

/-! A sequence of comparisons may be read all at once. Unsettled
entries are given a temporary value, and the computed ranks are
used only if every comparison is settled. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}

lemma readTests_full {n b : ℕ} {α : Type} [DecidableEq α] (v : α → Row n)
    (x : Grid n b) (l : List α) (a : α → Bool) :
    readTests v x l a =
      if ∀ j ∈ l, (Binary.test (v j) x).isSome = true then
        some (fun j => if j ∈ l then (Binary.test (v j) x).getD false else a j)
      else none := by
  induction l generalizing a with
  | nil => simp [readTests]
  | cons j l ih =>
    rw [readTests]
    cases h : Binary.test (v j) x with
    | none => simp [h]
    | some b =>
      rw [Option.bind_some,ih]
      by_cases good : ∀ i ∈ l, (Binary.test (v i) x).isSome = true
      · rw [if_pos good,if_pos (List.forall_mem_cons.mpr ⟨by simp [h],good⟩)]
        congr 1
        funext i
        by_cases e : i = j
        · subst i; simp [h]
        simp [e,Function.update_of_ne]
      · simp [good]

open scoped Classical in
def allReady {n b d : ℕ} (a : Fin d → Row n) (x : Grid n b) :=
  ∀ i j, (Binary.test (difference a (i,j)) x).isSome = true

def batchRanks {n b d : ℕ} (a : Fin d → Row n) (x : Grid n b) :=
  ranks (fun k => (Binary.test (difference a k) x).getD false)

lemma read_all {n b d : ℕ} (a : Fin d → Row n) (x : Grid n b) :
    readRanks a x = if allReady a x then some (batchRanks a x) else none := by
  rw [readRanks,readTests_full]
  have he : (∀ j ∈ pairs (Fin d), (Binary.test (difference a j) x).isSome = true) ↔ allReady a x :=
    ⟨fun h i j => h (i,j) (mem_pairs _),fun h ⟨i,j⟩ _ => h i j⟩
  by_cases h : allReady a x
  · rw [if_pos (he.mpr h),if_pos h]
    simp only [mem_pairs,if_true,Option.map_some,batchRanks]
  · rw [if_neg (mt he.mp h),if_neg h]; rfl

lemma Gate.allFin (hx : Sized L x) (hn : Unary O L x f) (P : ∀ i, Fin (f i) → Prop)
    (body : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => decide (P (p i) (j i)))) :
    Gate O L x (fun i => decide (∀ j, P i j)) := by
  let S := fun i => univ.filter (fun j => ¬P i j)
  have he : Mask O L x S := by
    apply hn.vector hx (fun i j => decide (j ∈ S i))
    intro κ p j w hw hi hc
    apply ((body p j hw hi hc).map (!·)).cong
    intro i; simp [S]
  apply ((he.any hx).map (!·)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [S,Finset.Nonempty]
end
end BasisSampling.Program.Tape
