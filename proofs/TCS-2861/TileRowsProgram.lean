import RegionLists

/-! Generating the inequalities for the tile of a given order.
The coordinates may occupy the whole ambient space or either half. -/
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

def tileRows (s : Instance) {d : ℕ} (e : s.AxisIndex → Fin d) (a : s.Perm) :
    ArrayOf d (s.dim+1) :=
  Fin.cons (tileCap s.base s.basisFrame e a) (axisRows s (tileGaps s.base s.basisFrame e a))

lemma tile_rows_data (s : Instance) {d : ℕ} (e : s.AxisIndex → Fin d) (a : s.Perm) :
    data (tileRows s e a) = tileData s.base s.basisFrame e a := by
  rw [tileRows,data_cons,axis_data,tileData]

lemma Instance.frame_exact (s : Instance) (j k : s.AxisIndex) :
    queryFrame (independence s.I) s.base s.basisFrame j k =
    frameQ s.base s.basisFrame j k := by
  have H := (queryFrame_eq s.hm (independence_ok s.I) s.base s.basisFrame j k).trans
    (frameQ_eq s.base s.basisFrame j k).symm
  exact_mod_cast H

lemma Instance.slack_exact (s : Instance) (S : Subsets s.n) :
    querySlack (observed s.oracle) s.p S = slackQ s.I s.p S := by
  change querySlack (independence s.I) s.p S = _
  have H := (querySlack_eq s.hm (independence_ok s.I) s.p S).trans (slackQ_eq _ _ _).symm
  exact_mod_cast H

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    {e : ∀ i, (s i).AxisIndex → Fin (n i)}
    (he : AxisForms (s:=s) (fun i => (s i).oracle) L x (fun i j => Row.project (e i j)))
include h he

lemma coordinateRows :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i => firstRows (s i).base (s i).basisFrame (e i)) := by
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  unfold firstRows
  apply H.linear hw
  intro μ q k z hz hu hk
  have U := hu.seq (H.reindex q)
  have f := (U.conditioning hz).frameValue U hz (fun i => j (q i)) k
    (hu.seq (hc.reindex q)) hk
  exact ⟨f.congr (fun i => (s (p (q i))).frame_exact _ _),
    he (p ∘ q) k hz (hu.seq (hi.reindex q)) hk⟩

variable (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val))
include ha

lemma gapRows :
    AxisForms (s:=s) (fun i => (s i).oracle) L x
      (fun i => tileGaps (s i).base (s i).basisFrame (e i) (a i)) := by
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  unfold tileGaps
  apply H.linear hw
  intro μ q k z hz hu hk
  have U := hu.seq (H.reindex q)
  have Z := hu.seq (hi.reindex q)
  have f := Positions.change (τ:=fun i => a (p (q i)))
    (σ:=fun i => (s (p (q i))).base) (ha.pull (p ∘ q) Z) (U.orderPositions hz)
    hz (U.dim hz) (fun i => j (q i)) k (hu.seq (hc.reindex q)) hk
  exact ⟨f.rat hz,h.coordinateRows he (p ∘ q) k hz Z hk⟩

include hx
lemma capRow : Form (fun i => (s i).oracle) L x
    (fun i => tileCap (s i).base (s i).basisFrame (e i) (a i)) := by
  unfold tileCap
  refine Form.minus (Form.scalar (Fraction.constant _ hx 1)) ?_ hx
  apply h.linear hx
  intro κ p j w hw hi hc
  have H := hi.seq (h.reindex p)
  have u := H.slackFraction hw (Positions.prefixMask (σ:=fun i => (a (p i)).val) (ha.pull p hi) hw (H.dim hw) hc)
  exact ⟨u.congr (fun i => (s (p i)).slack_exact _),h.gapRows he a ha p j hw hi hc⟩

lemma tileDeck (hn : Unary (fun i => (s i).oracle) L x n) :
    Deck (fun i => (s i).oracle) L x (fun i => tileRows (s i) (e i) (a i)) := by
  unfold tileRows
  refine Deck.cons ?_ (h.capRow hx he a ha) hx hn
  exact h.axisDeck hx hn (fun i => tileGaps (s i).base (s i).basisFrame (e i) (a i))
    (h.gapRows he a ha)
end Computes
end
end BasisSampling.Program.Tape
