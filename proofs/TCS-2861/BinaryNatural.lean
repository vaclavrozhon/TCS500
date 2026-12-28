import Significant

/-! Binary natural numbers. Padding at the high end is discarded
before returning a word in the exact convention of the question. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Natural (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (f : ι → ℕ) :=
  Computes O L x (fun i => bin (f i))

lemma rev_bin (n : ℕ) : (bin n).reverse = revBits n (n.log2+1) := by
  simp [bin,revBits,List.map_reverse]

lemma bit_padded (n k j : ℕ) (h : n < 2^k) :
    (revBits n k)[j]?.getD false = n.testBit j := by
  by_cases hj : j < k
  · exact bit_low n k j hj
  · have he := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj))
    rw [List.getElem?_eq_none (by simp [revBits]; omega),bit_absent _ _ he]
    rfl

namespace Natural

lemma reindex (h : Natural O L x f) (p : κ → ι) :
    Natural (fun t => O (p t)) (fun t => L (p t)) (fun t => x (p t))
      (fun t => f (p t)) := Computes.reindex h p

lemma after (h : Natural O L y f) (k : Computes O L x y) : Natural O L x f :=
  k.seq h

lemma congr (h : Natural O L x f) (e : ∀ i, f i = g i) : Natural O L x g :=
  (funext e : f = g) ▸ h

lemma const (O : ι → Oracle) (hx : Sized L x) (m : ℕ) : Natural O L x (fun _ => m) :=
  Computes.constant O hx (bin m)

lemma width (h : Natural O L x f) (hx : Sized L x) :
    Unary O L x (fun i => (f i).log2+1) :=
  (Computes.length h hx).congr (fun _ => bin_len _)

lemma bit (h : Natural O L x f) (hx : Sized L x) (k : Unary O L x g) :
    Gate O L x (fun i => (f i).testBit (g i)) := by
  apply ((Computes.reverse h hx).bitAt k hx).congr
  intro i
  rw [rev_bin,bit_padded _ _ _ Nat.lt_log2_self]

lemma normalize (hx : Sized L x) (hg : Unary O L x g)
    (ht : ∀ i, f i < 2^(g i)) (hp : ∀ i, 0 < g i)
    (h : Computes O L x (fun i => revBits (f i) (g i))) : Natural O L x f := by
  have hw := h.significantLength hx hg ht
  apply ((h.takeBy hw hx).reverse hx).congr
  intro i
  have hh : (f i).log2+1 ≤ g i := by
    by_cases hz : f i = 0
    · rw [hz]; exact hp i
    · exact (Nat.log2_lt hz).mpr (ht i)
  apply List.reverse_inj.mp
  rw [List.reverse_reverse,rev_bin,revBits,revBits,←List.map_take,List.take_range,min_eq_left hh]

theorem build (hx : Sized L x) (hg : Unary O L x g)
    (ht : ∀ i, f i < 2^(g i)) (hp : ∀ i, 0 < g i)
    (read : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < g (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => (f (p i)).testBit (j i))) :
    Natural O L x f :=
  normalize hx hg ht hp (hg.tabulate hx (fun i => (f i).testBit) read)

end Natural
end
end BasisSampling.Program.Tape
