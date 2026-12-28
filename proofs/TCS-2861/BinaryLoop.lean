import BinaryAdd

/-! Counted loops with binary accumulators. An upper bound for the
values along the trace costs only its binary length. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Small (L f : ι → ℕ) := Short L (fun i => (f i).log2+1)

lemma Small.ofShort (h : Short L f) : Small L f :=
  (h.add (.const L 1)).below (fun _ => Nat.add_le_add_right (Nat.log2_le_self _) _)

lemma Small.ofBits (h : Short L g) (e : ∀ i, f i < 2^(g i)) : Small L f := by
  apply (h.add (.const L 1)).below
  intro i
  by_cases hz : f i = 0
  · rw [hz]; exact Nat.add_le_add_right (Nat.zero_le _) _
  exact Nat.add_le_add_right ((Nat.log2_lt hz).mpr (e i)).le 1

lemma Small.reindex (h : Small L f) (p : κ → ι) :
    Small (fun t => L (p t)) (fun t => f (p t)) := Short.reindex h p

lemma Small.below (h : Small L f) (e : ∀ i, g i ≤ f i) : Small L g :=
  Small.ofBits h (fun i => (e i).trans_lt Nat.lt_log2_self)

lemma Natural.small (h : Natural O L x f) : Small L f := by
  have b := Computes.size h
  simpa only [Small,Sized,bin_len] using b

theorem Unary.forValue (hf : Unary O L x f) (hx : Sized L x) (v : ι → ℕ → ℕ)
    (start : Natural O L x (fun i => v i 0)) (hg : Small L g)
    (bounded : ∀ i j, j ≤ f i → v i j ≤ g i)
    (body : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < f (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => v (p i) (j i)) →
      Natural (fun i => O (p i)) (fun i => L (p i)) w (fun i => v (p i) (j i+1))) :
    Natural O L x (fun i => v i (f i)) := by
  apply hf.forNat hx (fun i j => bin (v i j)) start _ body
  intro κ p j hj
  have e := (hg.reindex p).below (g:=fun t => v (p t) (j t))
    (fun t => bounded _ _ (hj t))
  simpa only [Small,Sized,bin_len] using e

lemma Unary.binary (h : Unary O L x f) (hx : Sized L x) : Natural O L x f := by
  apply h.forValue hx (fun _ j => j) (Natural.const O hx 0)
    (Small.ofShort h.short) (fun _ _ hj => hj)
  intro κ p j _ w hw _ _ hs
  exact hs.add (Natural.const _ hw 1) hw
end
end BasisSampling.Program.Tape
