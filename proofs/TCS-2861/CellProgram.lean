import AxisForms

/-! The exact rational entries needed to transform a simplex point
and the added displacement, for an arbitrary current permutation. -/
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
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}

lemma Computes.slackFraction
    (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    {S : ∀ i, Subsets (s i).n} (hs : Mask O L x S) :
    Fraction O L x (fun i => querySlack (observed (O i)) (s i).p (S i)) := by
  let a := fun i j => if j ∈ S i then (s i).p j else 0
  have ht : Fraction O L x (fun i => ∑ j, a i j) := by
    apply Fraction.sum hx (h.dim hx)
    intro κ p j w hw hi hc
    have q := (hi.seq (h.reindex p)).entry hw j hc
    apply (((hs.pull p hi).mem hw j hc).pickRat hw q (.constant _ hw 0)).congr
    intro i; simp [a]
  apply (((hs.rank hx).rat hx).sub ht hx).congr
  intro i
  simp [a,querySlack]

lemma Computes.cellValue (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (ht : Positions O L x (fun i => (τ i).val)) (hu : Positions O L x (fun i => (σ i).val))
    (j k : ∀ i, (s i).AxisIndex) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Fraction O L x (fun i => queryCell (observed (O i)) (τ i) (σ i) (j i) (k i)) := by
  have v := h.slackFraction hx (hu.prefixMask hx (h.dim hx) hk)
  exact ((Positions.change (τ:=τ) (σ:=σ) ht hu hx (h.dim hx) j k hj hk).rat hx).mul
    (v.inv hx) hx

lemma StoredColumns.frameValue (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j k : ∀ i, (s i).AxisIndex)
    (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val))
    (hk : Unary (fun i => (s i).oracle) L x (fun i => (k i).val)) :
    Fraction (fun i => (s i).oracle) L x (fun i =>
      queryFrame (independence (s i).I) (s i).base (c i) (j i) (k i)) := by
  have u := v.lookup h hx k hk
  exact h.cellValue (τ:=fun i => (s i).base) (σ:=fun i => (c i (k i)).1) hx
    (h.orderPositions hx) u.left.positions j (fun i => (c i (k i)).2) hj u.right

lemma Unary.radius (h : Unary O L x f) (hx : Sized L x) :
    Fraction O L x (fun i => width (f i)) := by
  have a := (h.binary hx).rat hx
  have b := (Fraction.constant O hx 8).mul (a.mul a hx) hx
  apply ((Fraction.constant O hx 1).div b hx).congr
  intro i; simp [width,pow_two]

lemma Form.offset (h : Unary O L x f) (hx : Sized L x)
    (a : ∀ i, Fin (m i)) (ha : Unary O L x (fun i => (a i).val)) (t : Bool) :
    Form O L x (fun i => Minimize.offset (f i) t (a i)) := by
  have r := h.radius hx
  have u := (Fraction.constant O hx 2).mul r hx
  have v := ((Fraction.constant O hx (if t then 2 else -2)).mul r hx).sub r hx
  exact ((Form.project hx a ha).times u hx).plus (Form.scalar v) hx
end
end BasisSampling.Program.Tape
