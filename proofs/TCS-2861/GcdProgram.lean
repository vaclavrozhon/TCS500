import GcdSteps

/-! Running the Euclidean algorithm in time polynomial in the
binary lengths, uniformly for the original oracle machine. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Small.maximum (h : Small L f) (k : Small L g) :
    Small L (fun i => max (f i) (g i)) := by
  apply Small.ofBits (Short.add h k)
  intro i
  exact max_lt
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

lemma Small.sized (h : Small L f) : Sized L (fun i => bin (f i)) := by
  simpa only [Small,Sized,bin_len] using h

namespace Euclid
variable {s : ι → ℕ × ℕ}

def Pair (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (s : ι → ℕ × ℕ) :=
  Natural O L x (fun i => (s i).1) ∧ Natural O L x (fun i => (s i).2)

def code (s : ℕ × ℕ) := frame (bin s.1) (bin s.2)
lemma Pair.encode (h : Pair O L x s) (hx : Sized L x) :
    Computes O L x (fun i => code (s i)) := Computes.pair h.1 h.2 hx

lemma Pair.decode (h : Computes O L x (fun i => code (s i))) : Pair O L x s :=
  ⟨h.left,h.right⟩

lemma Pair.pass (h : Pair O L x s) (hx : Sized L x) :
    Pair O L x (fun i => step (s i)) := by
  have hh := h.2.equal (Natural.const O hx 0) hx
  constructor
  · apply (hh.pickNat hx h.1 h.2).congr
    intro i; simp [step,apply_ite Prod.fst]
  · apply (hh.pickNat hx h.2 (h.1.mod h.2 hx)).congr
    intro i; simp [step,apply_ite Prod.snd]

lemma Pair.run (h : Pair O L x s) (hx : Sized L x) :
    Pair O L x (fun i => state (s i) ((s i).2.log2+1)) := by
  apply Pair.decode
  apply (h.2.width hx).forNat hx (fun i j => code (state (s i) j)) (h.encode hx)
  · intro κ p j _
    have ht := (h.1.small.maximum h.2.small).reindex p
    have hu := fun t => bounded (s (p t)) (j t)
    exact sized_frame (ht.below (fun t => (le_max_left _ _).trans (hu t))).sized
      (ht.below (fun t => (le_max_right _ _).trans (hu t))).sized
  · intro κ p j _ w hw _ _ hs
    exact (((Pair.decode hs).pass hw).pass hw).encode hw

end Euclid

lemma Natural.gcd (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Natural O L x (fun i => (f i).gcd (g i)) := by
  have p : Euclid.Pair O L x (fun i => (f i,g i)) := ⟨h,k⟩
  exact (p.run hx).1.congr (fun _ => Euclid.finish _)

end
end BasisSampling.Program.Tape
