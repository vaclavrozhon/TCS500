import EllipseProgram

/-! Locating the first coordinate that lies outside the unit cube.
The gradient branch remains well-defined when several coordinates
of the center coincide. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize

lemma first_iff {n : ℕ} (S : Subsets n) (j : Fin n) (h : S.Nonempty) :
    (j ∈ S ∧ ¬(S.filter (fun k => k < j)).Nonempty) ↔ j = S.min' h := by
  constructor
  · rintro ⟨hj,he⟩
    refine le_antisymm (le_of_not_gt fun hl => ?_) (min'_le S j hj)
    exact he ⟨_,mem_filter.mpr ⟨min'_mem _ _,hl⟩⟩
  · rintro rfl
    refine ⟨min'_mem _ _,?_⟩
    rintro ⟨k,hk⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact (not_lt_of_ge (min'_le S k h₁)) h₂

namespace Mask
variable {S : ∀ i, Subsets (f i)}

lemma any (h : Mask O L x S) (hx : Sized L x) :
    Gate O L x (fun i => decide (S i).Nonempty) := by
  apply ((Unary.constant O hx 0).lt (h.cardinal hx) hx).congr
  intro i; simp [card_pos]

lemma first (h : Mask O L x S) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (j i ∈ S i ∧ ¬((S i).filter (fun k => k < j i)).Nonempty)) := by
  let T := fun i => (S i).filter (fun k => k < j i)
  have he : Mask O L x T := by
    apply (h.dimension hx).vector hx (fun i k => decide (k ∈ T i))
    intro κ p k w hw hi hc
    have mem := (h.pull p hi).mem hw k hc
    have lt : Gate (fun t => O (p t)) (fun t => L (p t)) w
        (fun i => decide (k i < j (p i))) := hc.lt ((hj.reindex p).after hi) hw
    apply (mem.two lt hw (· && ·)).cong
    intro i; simp [T]
  apply ((h.mem hx j hj).two (he.any hx) hx (fun b c => b && !c)).cong
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [T,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
end Mask

lemma Ellipse.out (h : Ellipse O L x E) (hx : Sized L x) (hn : Unary O L x f) :
    Mask O L x (fun i => outside (E i)) := by
  apply hn.vector hx (fun i j => decide (j ∈ outside (E i)))
  intro κ p j w hw hi hc
  have b := (h.1.pull p hi).get hw j hc
  have d := ((h.2.2.reindex p).after hi).cast hw
  apply (b.1.two (d.less b hw) hw (· || ·)).cong
  intro i; simp [outside]

lemma Ellipse.order (h : Ellipse O L x E) (hn : Unary O L x f) :
    Positions O L x (fun i => arrange (E i)) := by
  have hc : Comparable O L x (fun i j => -(E i).b j) := by
    intro κ p j k w hw hi hj hk
    have b := h.1.pull p hi
    exact ((b.get hw j hj).neg hw).less ((b.get hw k hk).neg hw) hw
  intro κ p j w hw hi hj
  exact Comparable.sort (a:=fun i j => -(E i).b j) hc hn p j hw hi hj
end
end BasisSampling.Program.Tape
