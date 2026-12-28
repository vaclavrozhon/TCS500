import TileRowsProgram

/-! The two systems of inequalities have at most 4d+2 rows and at
most 2d coordinates, where d is the number of free positions. This
makes the path algorithm affordable in the correction branch. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma Instance.capacity_le (s : Instance) {m n : ℕ} (hm : m ≤ 4*s.dim+2) (hn : n ≤ 2*s.dim) :
    capacity m n ≤ s.allowance^81 := by
  have hd : s.dim ≤ s.n+1 := free_le _ _ _
  have hx : s.n ≤ s.input.length := Rare.dimension_le _
  have he : m+2*n+8 ≤ (s.input.length+2)*9 := by omega
  rw [capacity,Instance.allowance,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [mul_pow,show (9:ℕ)^2 = 81 from rfl] using Nat.pow_le_pow_left he 2

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h

lemma singleCoords :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i j => Row.project ((s i).layout j)) := by
  intro κ p j w hw hi hc
  exact Form.project hw _ ((hi.seq (h.reindex p)).axisRank hw j hc)

lemma leftCoords :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i j => Row.project ((s i).pairLayout (.inl j))) := by
  intro κ p j w hw hi hc
  exact Form.project hw _ ((hi.seq (h.reindex p)).axisRank hw j hc)

lemma rightCoords :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i j => Row.project ((s i).pairLayout (.inr j))) := by
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  exact Form.project hw _ ((H.dimensionOf hw).add (H.axisRank hw j hc) hw)
end Computes

theorem implement_tile : TileAlgorithm := by
  intro ι s L x h hx hs a ha
  have d := h.dimensionOf hx
  have P := h.tileDeck hx (s:=s) (e:=fun i => (s i).layout) (h.singleCoords) a ha d
  have B : Short L (fun i => capacity ((s i).dim+1) (s i).dim) :=
    (hs.pow 81).below (fun i => (s i).capacity_le (by omega) (by omega))
  apply (P.volume hx d.succ d B).congr
  intro i
  rw [tile_rows_data]
  rfl

end
end BasisSampling.Program.Tape
