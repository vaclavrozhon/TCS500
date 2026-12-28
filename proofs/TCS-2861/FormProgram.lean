import RationalSum

/-! Computing rational affine forms by indexed access to their
bias and coefficients. All coordinates use reduced fractions. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}

lemma Natural.rat (h : Natural O L x f) (hx : Sized L x) :
    Fraction O L x (fun i => (f i:ℚ)) :=
  ((h.cast hx).rat hx).congr (by intro i; simp)

lemma Gate.pickRat {a d : ι → ℚ} {t : ι → Bool} (h : Gate O L x t)
    (hx : Sized L x) (u : Fraction O L x a) (v : Fraction O L x d) :
    Fraction O L x (fun i => if t i then a i else d i) := by
  apply Computes.fraction
  apply (Computes.choose h hx (u.word hx) (v.word hx)).congr
  intro i; simp [apply_ite ratWord]

lemma Fraction.abs {a : ι → ℚ} (h : Fraction O L x a) (hx : Sized L x) :
    Fraction O L x (fun i => |a i|) := by
  apply ((h.less (.constant _ hx 0) hx).pickRat hx (h.neg hx) h).congr
  intro i
  simp only [decide_eq_true_eq]
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

def Form (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {m : ι → ℕ}
    (a : ∀ i, Row (m i)) :=
  Fraction O L x (fun i => (a i).bias) ∧
  ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (m (p t))) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
    Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
    Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => (a (p i)).coef (j i))

namespace Form
lemma pull (h : Form O L x u) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Form (fun i => O (p i)) (fun i => L (p i)) w (fun i => u (p i)) := by
  refine ⟨h.1.pull p hi,?_⟩
  intro μ q j z hz he hc
  exact h.2 (p ∘ q) j hz (he.seq (hi.reindex q)) hc

lemma scalar {a : ι → ℚ} (h : Fraction O L x a) :
    Form O L x (fun i => Row.scalar (n:=m i) (a i)) := by
  refine ⟨h,?_⟩
  intro κ p j w hw hi hc
  exact Fraction.constant _ hw 0

lemma project (hx : Sized L x) (a : ∀ i, Fin (m i))
    (h : Unary O L x (fun i => (a i).val)) :
    Form O L x (fun i => Row.project (a i)) := by
  refine ⟨Fraction.constant _ hx 0,?_⟩
  intro κ p j w hw hi hc
  have he := ((h.reindex p).after hi).equal hc hw
  apply (he.pickRat hw (.constant _ hw 1) (.constant _ hw 0)).congr
  intro i; simp [Row.project,Fin.val_inj]

lemma plus (h : Form O L x u) (k : Form O L x v) (hx : Sized L x) :
    Form O L x (fun i => (u i).plus (v i)) := by
  refine ⟨h.1.add k.1 hx,?_⟩
  intro κ p j w hw hi hc
  exact (h.2 p j hw hi hc).add (k.2 p j hw hi hc) hw

lemma times (h : Form O L x u) {a : ι → ℚ} (k : Fraction O L x a) (hx : Sized L x) :
    Form O L x (fun i => (u i).times (a i)) := by
  refine ⟨k.mul h.1 hx,?_⟩
  intro κ p j w hw hi hc
  exact (k.pull p hi).mul (h.2 p j hw hi hc) hw

lemma minus (h : Form O L x u) (k : Form O L x v) (hx : Sized L x) :
    Form O L x (fun i => (u i).minus (v i)) :=
  h.plus (k.times (.constant _ hx (-1)) hx) hx
end Form
end
end BasisSampling.Program.Tape
