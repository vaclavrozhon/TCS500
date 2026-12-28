import SortPosition

/-! Any uniform comparison of two keys gives a program for all
positions in the sorted order, including the tie convention. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Comparable (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} {α : ι → Type} [∀ i, LinearOrder (α i)] (a : ∀ i, Fin (f i) → α i) :=
  ∀ {κ : Type} (p : κ → ι) (j k : ∀ t, Fin (f (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (k i).val) →
    Gate (fun i => O (p i)) (fun i => L (p i)) w
      (fun i => decide (a (p i) (j i) < a (p i) (k i)))

lemma Comparable.sort {α : ι → Type} [∀ i, LinearOrder (α i)]
    {a : ∀ i, Fin (f i) → α i} (h : Comparable O L x a) (hn : Unary O L x f) :
    Positions O L x (fun i => (Tuple.sort (a i)).symm) := by
  intro κ p j w hw hi hc
  let σ := fun t => (Tuple.sort (a (p t))).symm
  let S := fun t => pre (σ t) ((σ t) (j t)).val
  have mask : Mask (fun t => O (p t)) (fun t => L (p t)) w S := by
    apply ((hn.reindex p).after hi).vector hw (fun t k => decide (k ∈ S t))
    intro μ q k v hv hu hd
    have hj := (hc.reindex q).after hu
    have he := hu.seq (hi.reindex q)
    have lt := h (p ∘ q) k (fun t => j (q t)) hv he hd hj
    have gt := h (p ∘ q) (fun t => j (q t)) k hv he hj hd
    have idx : Gate (fun t => O (p (q t))) (fun t => L (p (q t))) v
        (fun i => decide (k i < j (q i))) := hd.lt hj hv
    apply (lt.three gt idx hv (fun l g t => l || (!g && t))).cong
    intro i
    simp only [S,σ,Function.comp_apply,mem_pre,←Fin.lt_def,earlier]
    by_cases b : a (p (q i)) (k i) < a (p (q i)) (j (q i))
    · simp [b]
    rcases (le_of_not_gt b).eq_or_lt with e|e
    · simp [e]
    simp [b,e,ne_of_gt e]
  exact (mask.cardinal hw).congr (fun _ => card_position _ _)

namespace Positions
variable {σ : ∀ i, Order (f i)}
lemma pull (h : Positions O L x σ) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Positions (fun i => O (p i)) (fun i => L (p i)) w (fun i => σ (p i)) := by
  intro μ q j v hv hu hc
  exact h (p ∘ q) j hv (hu.seq (hi.reindex q)) hc

lemma prefixMask (h : Positions O L x σ) (hx : Sized L x)
    (hn : Unary O L x f) (hg : Unary O L x g) : Mask O L x (fun i => pre (σ i) (g i)) := by
  apply hn.vector hx (fun i j => decide (j ∈ pre (σ i) (g i)))
  intro κ p j w hw hi hc
  apply ((h p j hw hi hc).lt ((hg.reindex p).after hi) hw).congr
  intro i; simp

end Positions
end
end BasisSampling.Program.Tape
