import GridComparison

/-! A tagged permutation. On a request for more digits the tag is
false, and the payload is the base order computed from the input.
This makes projection uniform even after an unresolved comparison. -/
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

def optionWord (s : Instance) (t : Option s.Perm) :=
  t.isSome :: permutationWord (t.getD s.base).val

def ResultOrder (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {s : ι → Instance} (t : ∀ i, Option (s i).Perm) :=
  Computes O L x (fun i => optionWord (s i) (t i))

namespace ResultOrder
variable {t r : ∀ i, Option (s i).Perm}

lemma success (h : ResultOrder O L x t) :
    Gate O L x (fun i => (t i).isSome) := Computes.head h

lemma contents (h : ResultOrder O L x t) :
    Positions O L x (fun i => ((t i).getD (s i).base).val) := by
  intro κ p j w hw hi hc
  exact (Computes.uncons h).positions p j hw hi hc

lemma pull (h : ResultOrder O L x t) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    ResultOrder (s:=fun i => s (p i)) (fun i => O (p i)) (fun i => L (p i)) w (fun i => t (p i)) :=
  hi.seq (Computes.reindex h p)

lemma present (hx : Sized L x) (hn : Unary O L x (fun i => (s i).n))
    (σ : ∀ i, (s i).Perm) (h : Positions O L x (fun i => (σ i).val)) :
    ResultOrder (s:=s) O L x (fun i => some (σ i)) :=
  (h.word hx hn).cons true

lemma absent (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x (fun _ => none) :=
  (Positions.word (σ:=fun i => (s i).order) (h.orderPositions hx) hx (h.dim hx)).cons false

lemma choose {q : ι → Bool} (k : Gate O L x q) (hx : Sized L x)
    (u : ResultOrder O L x t) (v : ResultOrder O L x r) :
    ResultOrder (s:=s) O L x (fun i => if q i then t i else r i) := by
  apply (Computes.choose k hx u v).congr
  intro i
  simp [apply_ite (optionWord (s i))]

lemma congr (h : ResultOrder O L x t) (e : ∀ i, t i = r i) : ResultOrder O L x r :=
  (funext e : t = r) ▸ h

lemma bound (hn : Short L (fun i => (s i).n)) (t : ∀ i, Option (s i).Perm) :
    Sized L (fun i => optionWord (s i) (t i)) :=
  Short.add (permutation_size (σ:=fun i => ((t i).getD (s i).base).val) hn) (.const _ 1)

lemma proceed {a : ι → Option Bool} (k : Verdict (fun i => (s i).oracle) L x a)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (u : ResultOrder (fun i => (s i).oracle) L x t) (v : ResultOrder (fun i => (s i).oracle) L x r) :
    ResultOrder (s:=s) (fun i => (s i).oracle) L x
      (fun i => (a i).bind (fun b => if b then t i else r i)) := by
  apply (choose k.1 hx (choose k.2 hx u v) (absent h hx)).congr
  intro i
  cases a i with
  | none => rfl
  | some b => cases b <;> rfl
end ResultOrder
end
end BasisSampling.Program.Tape
