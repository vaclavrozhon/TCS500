import StepProgram
import ReadLayout

/-! The first j steps of a walk use the first j blocks of digits.
A total indexing convention lets us describe every intermediate tape,
and we prove that the machine reads only within the given grid. -/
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

def window {m b : ℕ} (a : Grid m b) (hb : 0 < b) (l n : ℕ) : Grid n b :=
  fun i => if h : l+i.val < m then a ⟨l+i.val,h⟩ else ⟨0,hb⟩

lemma Digits.windowOf (h : Digits O L x D) (hb : ∀ i, 0 < b i) (hl : Unary O L x f)
    (bound : ∀ i, f i + g i ≤ m i) :
    Digits O L x (fun i => window (D i) (hb i) (f i) (g i)) := by
  intro κ p j w hw hi hc
  have he (i : κ) : f (p i)+(j i).val < m (p i) :=
    lt_of_lt_of_le (Nat.add_lt_add_left (j i).isLt _) (bound _)
  let a := fun i => (⟨f (p i)+(j i).val,he i⟩ : Fin (m (p i)))
  have ha := ((hl.reindex p).after hi).add hc hw
  apply (h p a hw hi ha).congr
  intro i
  simp [window,he,a]

lemma window_step {α : Type} {m n b : ℕ} (a : Grid m b)
    (hb : 0 < b) (g : α → Grid n b → Option α) (r : α) (j : ℕ) :
    successive g r (j+1) (window a hb 0 (n*(j+1))) =
      (successive g r j (window a hb 0 (n*j))).bind
        (fun i => g i (window a hb (n*j) n)) := by
  rw [successive]
  let e := finSumFinEquiv.trans (finCongr (Nat.mul_succ n j).symm)
  have he : (fun k => window a hb 0 (n*(j+1)) (e (.inl k))) = window a hb 0 (n*j) := rfl
  have hr : (fun k => window a hb 0 (n*(j+1)) (e (.inr k))) = window a hb (n*j) n := by
    funext k
    unfold window
    have hh : (e (.inr k)).val = n*j+k.val := rfl
    simp only [Nat.zero_add,hh]
  rw [he,hr]

namespace Instance
abbrev block (s : Instance) := 2*s.dim+1+1

def walkPrefix (s : Instance) (c : s.Columns) {m b : ℕ} (a : Grid m b)
    (hb : 0 < b) (j : ℕ) :=
  successive (stepAt s.hm (independence_ok s.I) s.base c s.layout) s.base j
    (window a hb 0 (s.block*j))

lemma walkPrefix_step (s : Instance) (c : s.Columns) {m b : ℕ} (a : Grid m b)
    (hb : 0 < b) (j : ℕ) :
    s.walkPrefix c a hb (j+1) = (s.walkPrefix c a hb j).bind
      (fun r => stepAt s.hm (independence_ok s.I) s.base c s.layout r
        (window a hb (s.block*j) s.block)) := by
  exact window_step a hb (stepAt s.hm (independence_ok s.I) s.base c s.layout) s.base j

lemma walkPrefix_eq (s : Instance) {k : ℕ} (hk : Stream.Holds k)
    (l : ℕ) (D : Prefix (Stream.capacity k s.input.length) l) :
    s.walkPrefix s.basisFrame D (by positivity) (stepsNeeded s.p (precise s.input)) =
      s.path hk l D := by
  unfold path runPath walkPrefix
  congr 1
  funext j
  have he := lt_of_lt_of_le j.isLt (s.slots hk)
  simp [window,he]
  rfl

end Instance
end
end BasisSampling.Program.Tape
