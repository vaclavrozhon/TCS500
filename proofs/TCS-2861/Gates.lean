import CounterMath

/-! Finite Boolean gates and tabulation over a short initial segment.
Each output bit may use the original input and its own index. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Gate (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (p : ι → Bool) :=
  Computes O L x (fun i => [p i])
namespace Gate
variable {p q r : ι → Bool}

lemma cong (h : Gate O L x p) (e : ∀ i, p i = q i) : Gate O L x q :=
  (funext e : p = q) ▸ h

lemma map (h : Gate O L x p) (u : Bool → Bool) : Gate O L x (fun i => u (p i)) :=
  Computes.test h (fun a => u (a.getD false))

lemma choose (h : Gate O L x p) (hx : Sized L x) (t : Gate O L x q) (e : Gate O L x r) :
    Gate O L x (fun i => if p i then q i else r i) := by
  apply (Computes.choose h hx t e).congr
  intro i
  cases hp : p i <;> simp [hp]

lemma two (h : Gate O L x p) (k : Gate O L x q) (hx : Sized L x) (u : Bool → Bool → Bool) :
    Gate O L x (fun i => u (p i) (q i)) := by
  apply (h.choose hx (k.map (u true)) (k.map (u false))).cong
  intro i; cases p i <;> rfl

lemma three (h : Gate O L x p) (k : Gate O L x q) (a : Gate O L x r)
    (hx : Sized L x) (u : Bool → Bool → Bool → Bool) :
    Gate O L x (fun i => u (p i) (q i) (r i)) := by
  apply (h.choose hx (k.two a hx (u true)) (k.two a hx (u false))).cong
  intro i; cases p i <;> rfl

end Gate

theorem Unary.tabulate (hf : Unary O L x f) (hx : Sized L x) (b : ι → ℕ → Bool)
    (read : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < f (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => b (p i) (j i))) :
    Computes O L x (fun i => (List.range (f i)).map (b i)) := by
  apply hf.forNat hx (fun i j => (List.range j).map (b i))
  · simpa only [List.range_zero,List.map_nil] using Computes.constant O hx []
  · intro κ p j hj
    exact (hf.short.reindex p).below (fun t => by simpa using hj t)
  · intro κ p j hj w hw hi hc hs
    apply (hs.append (read p j hj hw hi hc) hw).congr
    intro t; simp [List.range_succ]
end
end BasisSampling.Program.Tape
