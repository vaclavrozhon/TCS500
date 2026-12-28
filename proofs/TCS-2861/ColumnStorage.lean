import RayProgram

/-! An order is a table of unary positions. The column table stores
one such order and one prefix length per axis. Its size depends only
on the ground set size and the dimension, even during pivoting. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

def permutationWord {n : ℕ} (a : Order n) : Bits := tab (fun j => marks (a j).val)

lemma Positions.word (h : Positions O L x σ) (hx : Sized L x) (hn : Unary O L x f) :
    Computes O L x (fun i => permutationWord (σ i)) := by
  apply Table.make (a:=fun i j => marks (σ i j).val) hx hn
  intro κ p j w hw hi hc
  exact h p j hw hi hc

lemma Computes.positions (h : Computes O L x (fun i => permutationWord (σ i))) :
    Positions O L x σ := by
  intro κ p j w hw hi hc
  exact Table.read (a:=fun i k => marks (σ (p i) k).val) (hi.seq (h.reindex p)) hw j hc

lemma permutation_size (hn : Short L f) : Sized L (fun i => permutationWord (σ i)) := by
  apply tab_size (b:=fun i j => marks (σ i j).val) hn
  intro κ p j
  exact marks_size ((hn.reindex p).below (fun i => (σ (p i) (j i)).isLt.le))

def pairWord (s : Instance) (a : s.Perm × s.AxisIndex) :=
  frame (permutationWord a.1.val) (marks a.2.val)

def columnsWord (s : Instance) (c : s.Columns) :=
  tab (fun j => pairWord s (c (s.layout.symm j)))

lemma columns_size (hn : Short L (fun i => (s i).n)) (hd : Short L (fun i => (s i).dim)) :
    Sized L (fun i => columnsWord (s i) (c i)) := by
  apply tab_size (b:=fun i j => pairWord (s i) (c i ((s i).layout.symm j))) hd
  intro κ p j
  let a := fun i => c (p i) ((s (p i)).layout.symm (j i))
  refine sized_frame (permutation_size (σ:=fun i => (a i).1.val) (hn.reindex p)) (marks_size ?_)
  apply (hn.reindex p).below
  intro i
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp (a i).2.property).1)

def StoredColumns (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {s : ι → Instance} (c : ∀ i, (s i).Columns) :=
  Computes O L x (fun i => columnsWord (s i) (c i))

lemma StoredColumns.pull (h : StoredColumns O L x c)
    (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    StoredColumns (s:=fun i => s (p i)) (fun i => O (p i)) (fun i => L (p i)) w (fun i => c (p i)) :=
  hi.seq (Computes.reindex h p)

lemma StoredColumns.lookup (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Computes (fun i => (s i).oracle) L x (fun i => pairWord (s i) (c i (a i))) := by
  have hh := Table.read (a:=fun i j => pairWord (s i) (c i ((s i).layout.symm j)))
    v hx (fun i => (s i).layout (a i)) (h.axisRank hx a ha)
  exact hh.congr (by intro i; simp)

lemma StoredColumns.make
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (field : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => pairWord (s (p i)) (c (p i) (j i)))) :
    StoredColumns (fun i => (s i).oracle) L x c := by
  apply Table.make (a:=fun i j => pairWord (s i) (c i ((s i).layout.symm j))) hx (h.dimensionOf hx)
  intro κ p j w hw hi hc
  exact field p _ hw hi ((hi.seq (h.reindex p)).axisLength hw j hc)
end
end BasisSampling.Program.Tape
