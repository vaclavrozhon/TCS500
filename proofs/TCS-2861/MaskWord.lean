import IntegerSum

/-! Generating the membership masks required by the independence
oracle. Coordinates are written in the order of the official code. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Unary.equal (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Gate O L x (fun i => decide (f i = g i)) := (h.binary hx).equal (k.binary hx) hx

theorem Unary.vector (hf : Unary O L x f) (hx : Sized L x)
    (a : ∀ i, Fin (f i) → Bool)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Computes O L x (fun i => List.ofFn (a i)) := by
  have he : Computes O L x (fun i => (List.ofFn (a i)).take (f i)) := by
    apply hf.forNat hx (fun i j => (List.ofFn (a i)).take j)
    · simpa only [List.take_zero] using Computes.constant O hx []
    · intro κ p j _
      exact (hf.short.reindex p).below (fun t => by simp)
    · intro κ p j hj w hw hi hc hs
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      apply (hs.append (read p k hw hi hc) hw).congr
      intro i
      rw [List.take_succ_eq_append_getElem (by simpa using hj i),List.getElem_ofFn]
  exact he.congr (fun i => List.take_of_length_le (by simp))

def Mask (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (S : ∀ i, Subsets (f i)) := Computes O L x (fun i => setBits (S i))

namespace Mask
variable {S : ∀ i, Subsets (f i)}

lemma mem (h : Mask O L x S) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (j i ∈ S i)) := by
  apply (Computes.bitAt h hj hx).congr
  intro i; simp [setBits]

lemma dimension (h : Mask O L x S) (hx : Sized L x) :
    Unary O L x f := (Computes.length h hx).congr (by simp [setBits])

lemma pull (h : Mask O L x S) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Mask (fun i => O (p i)) (fun i => L (p i)) w (fun i => S (p i)) :=
  hi.seq (Computes.reindex h p)

lemma empty (hf : Unary O L x f) (hx : Sized L x) :
    Mask O L x (fun i => (∅ : Subsets (f i))) := by
  apply hf.vector hx (fun i j => decide (j ∈ (∅ : Subsets (f i))))
  intro κ p j w hw hi hc
  apply (Computes.constant _ hw [false]).congr
  intro i; simp

lemma put (h : Mask O L x S) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Mask O L x (fun i => insert (j i) (S i)) := by
  apply (h.dimension hx).vector hx (fun i k => decide (k ∈ insert (j i) (S i)))
  intro κ p k w hw hi hc
  have eq := hc.equal ((hj.reindex p).after hi) hw
  have mb := (h.pull p hi).mem hw k hc
  apply (eq.two mb hw (· || ·)).cong
  intro i; simp [Fin.val_inj]
end Mask
end
end BasisSampling.Program.Tape
