import SignedDivision

/-! Exact rational operations with reduction after every operation.
In particular, later size bounds for reduced fractions apply directly. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Fraction (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (a : ι → ℚ) :=
  Signed O L x (fun i => (a i).num) ∧ Natural O L x (fun i => (a i).den)

lemma Signed.rat {v : ι → ℤ} (h : Signed O L x v) (hx : Sized L x) :
    Fraction O L x (fun i => (v i : ℚ)) :=
  ⟨h.congr (fun _ => (Rat.num_intCast _).symm),
    (Natural.const O hx 1).congr (fun _ => (Rat.den_intCast _).symm)⟩

lemma Computes.entry {s : ι → Instance} (h : Computes O L x (fun i => (s i).input))
    (hx : Sized L x) (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Fraction O L x (fun i => (s i).p (j i)) := by
  have hh : Computes O L x (fun i => (s i).input ++ []) :=
    h.congr (fun _ => (List.append_nil _).symm)
  obtain ⟨sa,na,da⟩ := hh.coordinate hx j hj
  exact ⟨⟨sa,na⟩,da⟩

namespace Fraction
variable {a b : ι → ℚ}

lemma congr (h : Fraction O L x a) (he : ∀ i, a i = b i) : Fraction O L x b :=
  (funext he : a = b) ▸ h

lemma constant (O : ι → Oracle) (hx : Sized L x) (q : ℚ) :
    Fraction O L x (fun _ => q) :=
  ⟨.constant O hx q.num,.const O hx q.den⟩

lemma neg (h : Fraction O L x a) (hx : Sized L x) :
    Fraction O L x (fun i => -a i) := by
  refine ⟨(h.1.neg hx).congr ?_,h.2.congr ?_⟩ <;> intro i <;> simp

lemma add (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i + b i) := by
  have m := (h.1.mul (k.2.cast hx) hx).add (k.1.mul (h.2.cast hx) hx) hx
  have d := h.2.times k.2 hx
  have g := m.2.gcd d hx
  exact ⟨(m.edivNat g hx).congr (fun _ => (Rat.num_add _ _).symm),
    (d.div g hx).congr (fun _ => (Rat.den_add _ _).symm)⟩

lemma sub (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i - b i) :=
  (h.add (k.neg hx) hx).congr (fun _ => (sub_eq_add_neg _ _).symm)

lemma mul (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i * b i) := by
  have m := h.1.mul k.1 hx
  have d := h.2.times k.2 hx
  have g := m.2.gcd d hx
  exact ⟨(m.edivNat g hx).congr (fun _ => (Rat.num_mul _ _).symm),
    (d.div g hx).congr (fun _ => (Rat.den_mul _ _).symm)⟩

lemma inv (h : Fraction O L x a) (hx : Sized L x) :
    Fraction O L x (fun i => (a i)⁻¹) := by
  have e := h.1.2.equal (Natural.const O hx 0) hx
  refine ⟨((h.1.sign hx).mul (h.2.cast hx) hx).congr (fun _ => (Rat.num_inv _).symm),?_⟩
  apply (e.pickNat hx (Natural.const O hx 1) h.1.2).congr
  intro i; simp [Rat.den_inv]

lemma div (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Fraction O L x (fun i => a i / b i) :=
  (h.mul (k.inv hx) hx).congr (fun _ => (Rat.div_def _ _).symm)

lemma less (h : Fraction O L x a) (k : Fraction O L x b) (hx : Sized L x) :
    Gate O L x (fun i => decide (a i < b i)) := by
  apply ((h.1.mul (k.2.cast hx) hx).less (k.1.mul (h.2.cast hx) hx) hx).cong
  intro i
  simp only [Rat.lt_iff]

end Fraction
end
end BasisSampling.Program.Tape
