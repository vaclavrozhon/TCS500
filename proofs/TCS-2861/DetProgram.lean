import DetLength

/-! A uniform determinant computation on the tapes. The accumulator
contains a characteristic polynomial coefficient and a full matrix.
Reading the next coefficient uses integer division by the step index. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Determinant
variable {M : ∀ i, Mat (f i)}

lemma Matrices.trace (h : Matrices O L x M) (hx : Sized L x) (hn : Unary O L x f) :
    Signed O L x (fun i => (M i).trace) := by
  have v : Vec O L x (fun i j => M i j j) := by
    apply Vec.make hx hn
    intro κ p j w hw hi hc
    exact (h.pull p hi).get hw j j hc hc
  exact v.sum hx hn

lemma Matrices.updateDet (h : Matrices O L x M) (hx : Sized L x) (hn : Unary O L x f)
    (hj : Unary O L x g) {v : ∀ i, ℤ × Mat (f i)}
    (hp : Computes O L x (fun i => detWord (v i))) :
    Computes O L x (fun i => detWord (Determinant.tick (M i) (g i) (v i))) := by
  have u : Matrices O L x (fun i => (v i).2) := hp.right
  have B := u.mul h hx hn
  have c := ((B.trace hx hn).neg hx).edivNat (hj.succ.binary hx) hx
  let d := fun i => (-((v i).2 * M i).trace) / (↑(g i)+1:ℤ)
  have hc : Signed O L x d := c.congr (by intro i; simp [d])
  have e := Matrices.unit O hx hn
  have t : Matrices O L x (fun i => d i • (1 : Mat (f i)) + (v i).2 * M i) := by
    apply Matrices.make hx hn
    intro κ p j k w hw hi ha hb
    have r := (hc.pull p hi).mul ((e.pull p hi).get hw j k ha hb) hw
    apply (r.add ((B.pull p hi).get hw j k ha hb) hw).congr
    intro i; simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact (hc.word hx).pair t hx

lemma Unary.alternating (h : Unary O L x f) (hx : Sized L x) :
    Signed O L x (fun i => (-1:ℤ)^(f i)) := by
  apply Computes.integer
  apply h.forNat hx (fun _ j => intWord ((-1:ℤ)^j))
  · simpa only [pow_zero] using Computes.constant O hx (intWord 1)
  · intro κ p j _
    apply int_size
    simp only [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow]
    exact Small.ofShort (Short.const _ _)
  · intro κ p j _ w hw hi hc hs
    apply ((hs.integer.neg hw).word hw).congr
    intro i; simp [pow_succ]

theorem Matrices.determinant (h : Matrices O L x M) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => (M i).det) := by
  have hr : Computes O L x (fun i => detWord (compute (M i) (f i))) := by
    apply hn.forNat hx (fun i k => detWord (compute (M i) k))
    · exact (Computes.constant O hx (intWord 1)).pair (Matrices.unit O hx hn) hx
    · intro κ p j hj
      exact det_size (M:=fun t => M (p t)) (hn.short.reindex p)
        ((hn.short.reindex p).below hj) (Short.reindex (Computes.size h) p)
    · intro κ p j hj w hw hi hc hs
      exact (h.pull p hi).updateDet hw ((hn.reindex p).after hi) hc
        (v:=fun t => compute (M (p t)) (j t)) hs
  apply ((hn.alternating hx).mul hr.left.integer hx).congr
  intro i
  simpa only [value,Fintype.card_fin] using value_eq (M i)
end
end BasisSampling.Program.Tape
