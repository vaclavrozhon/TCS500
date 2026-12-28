import CellProgram

/-! Computing a spacing between consecutive sorted coordinates.
At the first coordinate the missing predecessor has value zero. -/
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

lemma Form.choose {t : ι → Bool} (h : Gate O L x t) (hx : Sized L x)
    (a : Form O L x u) (d : Form O L x v) :
    Form O L x (fun i => if t i then u i else v i) := by
  constructor
  · apply (h.pickRat hx a.1 d.1).congr
    intro i; by_cases e : t i = true <;> simp [e]
  · intro κ p j w hw hi hc
    have r : Gate (fun i => O (p i)) (fun i => L (p i)) w (fun i => t (p i)) :=
      hi.seq (Computes.reindex h p)
    apply (r.pickRat hw (a.2 p j hw hi hc) (d.2 p j hw hi hc)).congr
    intro i; by_cases e : t (p i) = true <;> simp [e]

def beforeIndex {d : ℕ} (i : Fin d) : Fin d := ⟨i.val-1,by omega⟩

lemma prior {d : ℕ} (i : Fin d) (h : (Iio i).Nonempty) :
    (Iio i).max' h = beforeIndex i := by
  have hh : (Iio i).max' h < i := mem_Iio.mp (max'_mem _ _)
  have he : beforeIndex i < i := by change i.val-1 < i.val; omega
  apply le_antisymm _ (le_max' _ _ (mem_Iio.mpr he))
  change ((Iio i).max' h).val ≤ i.val-1
  omega

lemma spacing_formula {d : ℕ} (t : Fin d → ℕ) (j : Fin d) :
    Spacings.interval (fun k => twin d (.inl k)) t j =
      (Row.project (twin d (.inl (Tuple.sort t j)))).minus
        (if 0 < j.val then Row.project (twin d (.inl (Tuple.sort t (beforeIndex j))))
         else Row.scalar 0) := by
  unfold Spacings.interval
  dsimp only [Spacings.projection]
  split
  · rename_i h
    have hj : 0 < j.val := by simpa [←card_pos] using h
    rw [if_pos hj,prior j h]
  · rename_i h
    have hj : ¬0 < j.val := by simpa [←card_pos] using h
    rw [if_neg hj]

lemma Form.interval (hx : Sized L x) (hd : Unary O L x f)
    (t : ∀ i, Fin (f i) → ℕ) (hs : Comparable O L x t)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Form O L x (fun i => Spacings.interval (fun k => twin (f i) (.inl k)) (t i) (j i)) := by
  have h : Positions O L x (fun i => (Tuple.sort (t i)).symm) := by
    intro κ p a w hw hi hc
    exact Comparable.sort (a:=t) hs hd p a hw hi hc
  have r (k : ∀ i, Fin (f i)) (hk : Unary O L x (fun i => (k i).val)) :
      Form O L x (fun i => Row.project (twin (f i) (.inl (Tuple.sort (t i) (k i))))) := by
    apply Form.project hx
    exact h.inverse hx hd k hk
  have pos : Gate O L x (fun i => decide (0 < (j i).val)) :=
    (Unary.constant O hx 0).lt hj hx
  have u := r (fun i => beforeIndex (j i)) (hj.sub (.constant _ hx 1) hx)
  simp_rw [spacing_formula]
  have z := Form.choose pos hx u (Form.scalar (Fraction.constant O hx 0))
  simp only [decide_eq_true_eq] at z
  exact (r j hj).minus z hx
end
end BasisSampling.Program.Tape
