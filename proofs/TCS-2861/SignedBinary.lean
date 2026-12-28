import GcdProgram

/-! Signed binary arithmetic, including the zero sign convention.
The two nonnegative parts simplify the proof for mixed signs. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Signed (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (a : ι → ℤ) :=
  Gate O L x (fun i => decide (a i < 0)) ∧ Natural O L x (fun i => (a i).natAbs)
variable {a b : ι → ℤ}

lemma Natural.cast (h : Natural O L x f) (hx : Sized L x) :
    Signed O L x (fun i => (f i : ℤ)) := by
  refine ⟨?_,h⟩
  apply (Computes.constant O hx [false]).congr
  intro i; simp

lemma Natural.diff (h : Natural O L x f) (k : Natural O L x g) (hx : Sized L x) :
    Signed O L x (fun i => (f i : ℤ) - (g i : ℤ)) := by
  refine ⟨(h.less k hx).cong ?_,((h.sub k hx).add (k.sub h hx) hx).congr ?_⟩
  · intro i; simp [sub_neg]
  · intro i; dsimp only; omega

lemma Gate.pickInt {p : ι → Bool} (h : Gate O L x p) (hx : Sized L x)
    (u : Signed O L x a) (v : Signed O L x b) :
    Signed O L x (fun i => if p i then a i else b i) := by
  constructor
  · apply (h.choose hx u.1 v.1).cong
    intro i; cases e : p i <;> simp [e]
  · apply (h.pickNat hx u.2 v.2).congr
    intro i; cases e : p i <;> simp [e]

namespace Signed

lemma congr (h : Signed O L x a) (he : ∀ i, a i = b i) : Signed O L x b :=
  (funext he : a = b) ▸ h

lemma constant (O : ι → Oracle) (hx : Sized L x) (c : ℤ) :
    Signed O L x (fun _ => c) :=
  ⟨Computes.constant O hx [decide (c < 0)],Natural.const _ hx _⟩

lemma pos (h : Signed O L x a) (hx : Sized L x) :
    Natural O L x (fun i => (a i).toNat) := by
  apply (h.1.pickNat hx (Natural.const O hx 0) h.2).congr
  intro i; simp only [decide_eq_true_eq]; split <;> omega

lemma negPart (h : Signed O L x a) (hx : Sized L x) :
    Natural O L x (fun i => (-a i).toNat) := by
  apply (h.1.pickNat hx h.2 (Natural.const O hx 0)).congr
  intro i; simp only [decide_eq_true_eq]; split <;> omega

lemma neg (h : Signed O L x a) (hx : Sized L x) : Signed O L x (fun i => -a i) :=
  ((h.negPart hx).diff (h.pos hx) hx).congr (fun _ => by omega)

lemma add (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i + b i) :=
  (((h.pos hx).add (k.pos hx) hx).diff ((h.negPart hx).add (k.negPart hx) hx) hx).congr
    (fun _ => by omega)

lemma sub (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i - b i) :=
  (h.add (k.neg hx) hx).congr (fun _ => (sub_eq_add_neg _ _).symm)

lemma mul (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Signed O L x (fun i => a i * b i) := by
  refine ⟨?_, (h.2.times k.2 hx).congr (fun _ => (Int.natAbs_mul _ _).symm)⟩
  have ha := (Natural.const O hx 0).less (h.pos hx) hx
  have hb := (Natural.const O hx 0).less (k.pos hx) hx
  apply ((ha.two k.1 hx (· && ·)).two (h.1.two hb hx (· && ·)) hx (· || ·)).cong
  intro i
  simp [mul_neg_iff]

lemma less (h : Signed O L x a) (k : Signed O L x b) (hx : Sized L x) :
    Gate O L x (fun i => decide (a i < b i)) :=
  (h.sub k hx).1.cong (fun i => by simp [sub_neg])

end Signed
end
end BasisSampling.Program.Tape
