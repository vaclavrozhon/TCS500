import ProposalProgram

/-! Transforming the proposal into scores for the elements and a
single inequality for membership in the selected tile. -/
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

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hv : AxisForms (fun i => (s i).oracle) L x V)
include h hx hv

lemma scoreForm (a : ∀ i, Fin (s i).n) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Form (fun i => (s i).oracle) L x (fun i => scoreRow (s i).base (V i) (a i)) := by
  unfold scoreRow
  apply h.linear hx
  intro κ p j w hw hi hc
  refine ⟨?_,hv p j hw hi hc⟩
  have e := hi.seq (h.reindex p)
  have he := e.orderPositions hw id (fun i => a (p i)) hw (Computes.refl _ hw)
    ((ha.reindex p).after hi)
  have lt : Gate (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => decide (((s (p i)).base.val (a (p i))).val < (j i).val)) := he.lt hc hw
  apply (lt.pickRat hw (.constant _ hw 1) (.constant _ hw 0)).congr
  intro i; simp

lemma rebaseForm (hs : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val))
    (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Form (fun i => (s i).oracle) L x (fun i =>
      Row.linear univ (changeQ (σ i) (s i).base (a i)) (V i)) := by
  apply h.linear hx
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have q := Positions.change (τ:=fun i => σ (p i)) (σ:=fun i => (s (p i)).base)
    (hs.pull p hi) (e.orderPositions hw) hw (e.dim hw)
    (fun i => a (p i)) j ((ha.reindex p).after hi) hc
  exact ⟨q.rat hw,hv p j hw hi hc⟩

lemma capForm (hs : Positions (fun i => (s i).oracle) L x (fun i => (σ i).val)) :
    Form (fun i => (s i).oracle) L x (fun i =>
      cap (independence (s i).I) (s i).base (σ i) (V i)) := by
  unfold cap
  apply Form.minus (Form.scalar (.constant _ hx 1)) _ hx
  apply h.linear hx
  intro κ p j w hw hi hc
  have e := hi.seq (h.reindex p)
  have u : Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => (σ (p i)).val) := by
    intro μ q a z hz hu hk
    exact hs (p ∘ q) a hz (hu.seq (hi.reindex q)) hk
  exact ⟨e.slackFraction hw (u.prefixMask hw (e.dim hw) hc),
    e.rebaseForm (σ:=fun i => σ (p i)) (V:=fun i => V (p i)) hw (hv.pull p hi) u j hc⟩
end Computes
end
end BasisSampling.Program.Tape
