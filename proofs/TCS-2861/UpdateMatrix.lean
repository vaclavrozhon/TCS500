import MaxCoordinate

/-! Integer parameters of a single ellipsoid update. The factors
used to clear the denominators are computable even in unary. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}

lemma Unary.denomE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => Geometry.Ellipsoid.denom (f i)) :=
  hn.mul (hn.prec hx) hx

lemma Unary.innerE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => inner (f i)) :=
  (hn.prec hx).mul ((hn.denomE hx).pow hx 2) hx

lemma Unary.factorE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => factor (f i)) :=
  ((hn.prec hx).pow hx 2).mul (hn.innerE hx) hx

lemma Unary.strideE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => stride (f i)) :=
  ((hn.prec hx).pow hx 2).mul (hn.denomE hx) hx

lemma Unary.fourE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => precision (f i)^2 + 4) :=
  ((hn.prec hx).pow hx 2).add (Unary.constant O hx 4) hx

lemma Unary.growthE (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => growth (f i)) := by
  have he := (hn.fourE hx).mul ((hn.innerE hx).add ((hn.prec hx).pow hx 2) hx) hx
  have ht := ((hn.strideE hx).mul hn hx).mul (hn.prec hx) hx
  exact ((hn.factorE hx).add ht hx).add (hn.mul he hx) hx

lemma Vec.rankUpdate (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Matrices O L x (fun i => rankOne (a i)) := by
  have u := h.rounded hx hn
  have outer := ((hn.fourE hx).binary hx).cast hx
  have innerC := ((hn.innerE hx).binary hx).cast hx
  have d := Matrices.unit O hx hn
  apply Matrices.make hx hn
  intro κ p j k w hw hi hc hd
  have m := (d.pull p hi).get hw j k hc hd
  have left := (innerC.pull p hi).mul m hw
  have right := ((u.pull p hi).get hw j hc).mul ((u.pull p hi).get hw k hd) hw
  apply ((outer.pull p hi).mul (left.sub right hw) hw).congr
  intro i
  simp only [rankOne,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  push_cast
  rfl
end
end BasisSampling.Program.Tape
