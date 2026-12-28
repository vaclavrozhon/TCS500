import CompareHeights

/-! Computing endpoint lists and projections as tables on the tapes. -/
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

lemma Form.wallValue {d : ι → Fin 2} (hx : Sized L x)
    (hd : Gate O L x (fun i => decide (d i = 0))) :
    Form O L x (fun i => Row.scalar (n:=n i) (wall (d i))) := by
  apply Form.scalar
  apply (hd.pickRat hx (.constant _ hx 2) (.constant _ hx (-2))).congr
  intro i; simp [wall]

lemma Form.candidate {u : ∀ i, Row (n i+1)} (a : Form O L x u) (hx : Sized L x)
    {d : ι → Fin 2} (hd : Gate O L x (fun i => decide (d i = 0))) :
    Form O L x (fun i => if Compute.crossing (d i) (u i) then (u i).root else Row.scalar (wall (d i))) := by
  have v := a.top hx
  have z := Fraction.constant O hx 0
  have w := hd.choose hx (v.less z hx) (z.less v hx)
  apply (Form.choose w hx (a.root hx) (Form.wallValue hx hd)).congr
  intro i
  by_cases e : d i = 0 <;> simp [Compute.crossing,e]

namespace Deck
variable {p : ∀ i, ArrayOf (n i+1) (m i)}
lemma ends (r : Deck O L x p) (hx : Sized L x) (hn : Unary O L x n) (hm : Unary O L x m)
    {d : ι → Fin 2} (hd : Gate O L x (fun i => decide (d i = 0))) :
    Deck O L x (fun i => endpoint (p i) (d i)) := by
  unfold endpoint
  refine Deck.cons ?_ (Form.wallValue hx hd) hx hn
  apply Deck.make hx hn hm
  intro κ q j w hw hi hc
  exact ((r.pull q hi).get hw j hc).candidate hw (hi.seq (hd.reindex q))

lemma faceTable (r : Deck O L x p) (hx : Sized L x) (hn : Unary O L x n) (hm : Unary O L x m)
    {u : ∀ i, Row (n i)} (h : Form O L x u) :
    Deck O L x (fun i => substitute (p i) (u i)) := by
  apply Deck.make hx hn hm
  intro κ q j w hw hi hc
  have a := (r.pull q hi).get hw j hc
  exact a.drop.plus ((h.pull q hi).times (a.top hw) hw) hw

end Deck
end
end BasisSampling.Program.Tape
