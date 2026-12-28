import SingleRegion

/-! Pair volume in the two copies of the rounded coordinates. In
each direction the two extra rows restrict the proposed displacement
to the translated cube used by the walk. -/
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

namespace Instance
variable (s : Instance)
def lowShift (j : s.AxisIndex) :=
  loRow (N s.p) (s.pairLayout (.inl j)) (s.pairLayout (.inr j))
def highShift (j : s.AxisIndex) :=
  hiRow (N s.p) (s.pairLayout (.inl j)) (s.pairLayout (.inr j))

def jointRows (a b : s.Perm) :=
  Fin.append
    (Fin.append (tileRows s (s.pairLayout ∘ Sum.inl) a)
                (tileRows s (s.pairLayout ∘ Sum.inr) b))
    (Fin.append (axisRows s s.lowShift) (axisRows s s.highShift))

lemma joint_data (a b : s.Perm) :
    data (s.jointRows a b) = pairData s.base s.basisFrame s.pairLayout a b := by
  rw [jointRows,data_append,data_append,data_append,tile_rows_data,tile_rows_data,axis_data,axis_data]
  rfl
end Instance

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
include h
lemma displacement :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i j =>
      diffRow ((s i).pairLayout (.inl j)) ((s i).pairLayout (.inr j))) := by
  intro κ p j w hw hi hc
  exact (h.rightCoords p j hw hi hc).minus (h.leftCoords p j hw hi hc) hw

lemma lowerShift :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i => (s i).lowShift) := by
  intro κ p j w hw hi hc
  have r := ((hi.seq (h.reindex p)).budgetN hw).radius hw
  exact (h.displacement p j hw hi hc).minus (Form.scalar r) hw

lemma upperShift :
    AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i => (s i).highShift) := by
  intro κ p j w hw hi hc
  have r := ((hi.seq (h.reindex p)).budgetN hw).radius hw
  exact (Form.scalar ((Fraction.constant _ hw 3).mul r hw)).minus (h.displacement p j hw hi hc) hw

lemma pairDeck (hx : Sized L x) (a b : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hb : Positions (fun i => (s i).oracle) L x (fun i => (b i).val)) :
    Deck (fun i => (s i).oracle) L x (fun i => (s i).jointRows (a i) (b i)) := by
  have d := (Unary.constant _ hx 2).mul (h.dimensionOf hx) hx
  have A := h.tileDeck (e:=fun i => (s i).pairLayout ∘ Sum.inl) hx h.leftCoords a ha d
  have B := h.tileDeck (e:=fun i => (s i).pairLayout ∘ Sum.inr) hx h.rightCoords b hb d
  have C := h.axisDeck hx d (fun i => (s i).lowShift) h.lowerShift
  have D := h.axisDeck hx d (fun i => (s i).highShift) h.upperShift
  exact (A.append B hx).append (C.append D hx) hx
end Computes

theorem implement_joint : JointAlgorithm := by
  intro ι s L x h hx hs a b ha hb
  have d := h.dimensionOf hx
  have n := (Unary.constant _ hx 2).mul d hx
  have m := (d.succ.add d.succ hx).add (d.add d hx) hx
  have B : Short L (fun i => capacity
      ((s i).dim+1+((s i).dim+1)+((s i).dim+(s i).dim)) (2*(s i).dim)) :=
    (hs.pow 81).below (fun i => (s i).capacity_le (by omega) le_rfl)
  apply ((h.pairDeck hx a b ha hb).volume hx m n B).congr
  intro i
  rw [Instance.joint_data]
  rfl

end
end BasisSampling.Program.Tape
