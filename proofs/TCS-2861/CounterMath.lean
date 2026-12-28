import CountedLoop

/-! Arithmetic on short counters. Multiplication runs a loop adding
the second factor while preserving both inputs. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare

lemma Unary.after (h : Unary O L y f) (k : Computes O L x y) : Unary O L x f :=
  k.seq h

lemma Unary.reindex (h : Unary O L x f) (p : κ → ι) :
    Unary (fun t => O (p t)) (fun t => L (p t)) (fun t => x (p t))
      (fun t => f (p t)) := Computes.reindex h p

lemma Unary.congr (h : Unary O L x f) (he : ∀ i, f i = g i) : Unary O L x g :=
  (funext he : f = g) ▸ h

lemma Unary.mul (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => f i * g i) := by
  apply h.forNat hx (fun i j => marks (j * g i))
  · simpa only [Unary,zero_mul] using Unary.constant O hx 0
  · intro κ p j hj
    exact marks_size (((h.short.mul k.short).reindex p).below
      (fun t => Nat.mul_le_mul_right _ (hj t)))
  · intro κ p j _ w hw hi _ hs
    have hh : Unary (fun t => O (p t)) (fun t => L (p t)) w (fun t => j t*g (p t)) := hs
    exact (hh.add ((k.reindex p).after hi) hw).congr (fun _ => (Nat.succ_mul _ _).symm)

lemma Unary.pow (h : Unary O L x f) (hx : Sized L x) (m : ℕ) :
    Unary O L x (fun i => f i ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using Unary.constant O hx 1
  | succ m ih => exact (ih.mul h hx).congr (fun _ => (pow_succ _ _).symm)

lemma Unary.lt (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Computes O L x (fun i => [decide (f i < g i)]) := by
  apply (Computes.nonempty (k.sub h hx)).congr
  intro i
  by_cases e : f i < g i
  · obtain ⟨m,hm⟩ : ∃ m, g i - f i = m+1 := ⟨g i - f i - 1, by omega⟩
    simp [e,marks,hm,List.replicate_succ]
  · simp [e,marks,show g i - f i = 0 by omega]

lemma Unary.le (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Computes O L x (fun i => [decide (f i ≤ g i)]) := by
  apply (h.lt k.succ hx).congr
  intro i; simp

lemma Computes.bitAt (h : Computes O L x y) (hj : Unary O L x f) (hx : Sized L x) :
    Computes O L x (fun i => [(y i)[f i]?.getD false]) := by
  apply ((h.dropBy hj hx).test (fun b => b.getD false)).congr
  intro i; simp [List.head?_drop]

end
end BasisSampling.Program.Tape
