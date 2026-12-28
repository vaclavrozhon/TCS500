import IntervalProgram

/-! Form the proposal directly in the original coordinates. The
machine never inverts the change of basis or constructs a comparison
tree. The coefficients are sums over the free axes. -/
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

lemma Comparable.pull {α : ι → Type} [∀ i, LinearOrder (α i)]
    {a : ∀ i, Fin (f i) → α i} (h : Comparable O L x a)
    (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Comparable (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) := by
  intro μ q j k z hz hu hj hk
  exact h (p ∘ q) j k hz (hu.seq (hi.reindex q)) hj hk

lemma Computes.proposalRow
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hu : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (t : ∀ i, Fin (s i).dim → ℕ) (ht : Comparable (fun i => (s i).oracle) L x t)
    (side : Bool) (a : ∀ i, (s i).AxisIndex)
    (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Form (fun i => (s i).oracle) L x (fun i =>
      propose (independence (s i).I) (s i).base (σ i) (c i)
        (s i).layout (twin (s i).dim) side (t i) (a i)) := by
  unfold propose
  apply Form.plus _ _ hx
  · apply h.linear hx
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have k := e.axisRank hw j hc
    refine ⟨?_,?_⟩
    · exact e.cellValue (τ:=fun i => (s (p i)).base) (σ:=fun i => σ (p i))
        hw (e.orderPositions hw) (hu.pull p hi) (fun i => a (p i)) j
        ((ha.reindex p).after hi) hc
    · exact Form.interval hw (e.dimensionOf hw) (fun i => t (p i))
        (ht.pull p hi) (fun i => (s (p i)).layout (j i)) k
  · apply h.linear hx
    intro κ p j w hw hi hc
    have e := hi.seq (h.reindex p)
    have k := e.axisRank hw j hc
    refine ⟨(hv.pull p hi).frameValue e hw (fun i => a (p i)) j ((ha.reindex p).after hi) hc,?_⟩
    apply Form.offset (e.budgetN hw) hw
    exact (e.dimensionOf hw).add k hw

theorem Computes.proposalForms
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (_hx : Sized L x)
    (hv : StoredColumns (fun i => (s i).oracle) L x c)
    (hu : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (t : ∀ i, Fin (s i).dim → ℕ) (ht : Comparable (fun i => (s i).oracle) L x t)
    (side : Bool) :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i =>
      propose (independence (s i).I) (s i).base (σ i) (c i)
        (s i).layout (twin (s i).dim) side (t i)) := by
  intro κ p j w hw hi hc
  exact (hi.seq (h.reindex p)).proposalRow (σ:=fun i => σ (p i)) hw (hv.pull p hi)
    (hu.pull p hi) (fun i => t (p i)) (ht.pull p hi) side j hc
end
end BasisSampling.Program.Tape
