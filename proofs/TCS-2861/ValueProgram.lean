import SortProgram

/-! A value oracle here means a computed signed integer on each
input mask. Only the original independence oracle is a primitive.
The scan keeps a minimizing prefix, including the empty prefix. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize
def Values (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (a : ∀ i, Subsets (f i) → ℤ) :=
  ∀ {κ : Type} (p : κ → ι) (S : ∀ t, Subsets (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Mask (fun i => O (p i)) (fun i => L (p i)) w S →
    Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (S i))

lemma Computes.forceValues {s : ι → Instance} (h : Computes O L x (fun i => (s i).input))
    (j k : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Values O L x (fun i => forceZ (observed (O i)) (s i).p (j i) (k i)) := by
  intro κ p S w hw hi hs
  exact (hi.seq (h.reindex p)).force hw hs (fun t => j (p t)) (fun t => k (p t))
    ((hj.reindex p).after hi) ((hk.reindex p).after hi)

namespace Values
variable {a : ∀ i, Subsets (f i) → ℤ} {σ : ∀ i, Order (f i)}
    {S T : ∀ i, Subsets (f i)}

lemma pull (h : Values O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Values (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q B v hv hu hb
  exact h (p ∘ q) B hv (hu.seq (hi.reindex q)) hb

lemma eval (h : Values O L x a) (hx : Sized L x) (hs : Mask O L x S) :
    Signed O L x (fun i => a i (S i)) := h id S hx (Computes.refl O hx) hs

lemma best (h : Values O L x a) (hx : Sized L x) (hs : Mask O L x S) (ht : Mask O L x T) :
    Mask O L x (fun i => better (a i) (S i) (T i)) := by
  have cmp := (h.eval hx ht).less (h.eval hx hs) hx
  apply (Computes.choose cmp hx ht hs).congr
  intro i
  simp only [better,decide_eq_true_eq]
  by_cases e : a i (S i) ≤ a i (T i)
  · simp [e,not_lt.mpr e]
  simp [e,lt_of_not_ge e]

lemma search (h : Values O L x a) (hx : Sized L x) (hn : Unary O L x f)
    (ht : Positions O L x σ) : Mask O L x (fun i => scan (a i) (σ i) (f i)) := by
  apply hn.forNat hx (fun i j => setBits (scan (a i) (σ i) j)) (Mask.empty hn hx)
  · intro κ p j _
    simpa only [Sized,setBits,List.length_ofFn] using hn.short.reindex p
  · intro κ p j _ w hw hi hc hs
    have hu := Positions.prefixMask (σ:=fun i => σ (p i)) (ht.pull p hi) hw ((hn.reindex p).after hi) hc.succ
    exact Values.best (a:=fun i => a (p i)) (h.pull p hi) hw hs hu

lemma slope (h : Values O L x a) (hx : Sized L x) (hn : Unary O L x f)
    (ht : Positions O L x σ) (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => gradient (a i) (σ i) (j i)) := by
  have k := ht id j hx (Computes.refl O hx) hj
  exact (h.eval hx (ht.prefixMask hx hn k.succ)).sub
    (h.eval hx (ht.prefixMask hx hn k)) hx

end Values
end
end BasisSampling.Program.Tape
