import PathBudget

/-! Uniform implementation of rational volume evaluation on the
four stacks. The outer loop enumerates the paths of integration.
The inner loop performs one projection per dimension. -/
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

lemma Computes.score {q : ∀ i, Packet (m i)} (h : Computes O L x (fun i => packetWord (q i)))
    (hx : Sized L x) (hm : Unary O L x m) (hk : Unary O L x (fun i => (q i).degree)) :
    Fraction O L x (fun i => (q i).score) := by
  have P : Deck O L x (fun i => (q i).p) := h.left
  have A : Deck O L x (fun i => (q i).a) := h.right.left
  have S : Fraction O L x (fun i => (q i).scale) := h.right.right.left.fraction
  have E : Gate O L x (fun i => decide (∀ j, 0 ≤ ((q i).p j).bias)) := by
    refine Gate.cong (Gate.allFin hx hm (fun i j => 0 ≤ ((q i).p j).bias) ?_) ?_
    · intro κ p j w hw hi hc
      have u := ((P.pull p hi).get hw j hc).1
      apply ((u.less (.constant _ hw 0) hw).map (!·)).cong
      intro i
      apply Bool.eq_iff_iff.mpr
      simp
    · exact fun _ => same_decision Iff.rfl
  have F : Fraction O L x (fun i => ∏ j, ((q i).a j).bias) := by
    apply Fraction.prod hx hk
    intro κ p j w hw hi hc
    exact ((A.pull p hi).get hw j hc).1
  apply (E.pickRat hx (S.mul F hx) (.constant _ hx 0)).congr
  intro i
  simp [Packet.score]

namespace Deck
variable {p : ∀ i, ArrayOf (n i) (m i)}
    (h : Deck O L x p) (hx : Sized L x) (hm : Unary O L x m) (hn : Unary O L x n)
    (hs : Short L (fun i => capacity (m i) (n i)))
include h hx hm hn hs

lemma path (z : Natural O L x f) :
    Fraction O L x (fun i => Packet.score (Packet.step^[n i] (Packet.start (p i) (f i)))) := by
  let a := fun i j => Packet.step^[j] (Packet.start (p i) (f i))
  have C : Computes O L x (fun i => packetWord (a i (n i))) := by
    apply hn.forNat hx (fun i j => packetWord (a i j))
    · apply packet_build hx
      · exact h
      · apply (Computes.constant O hx []).congr
        intro i; simp [a,Packet.start,tab,rows]
      · exact Fraction.constant O hx 1
      · exact z
    · intro κ q j hj
      exact trace_length (p:=fun i => p (q i)) (hm.short.reindex q) (hn.short.reindex q)
        (h.size.reindex q) (hs.reindex q) (z.small.reindex q) hj
    · intro κ q j hj w hw hi hc hu
      let S := fun i => a (q i) (j i)
      have H := fun i => Packet.trace_shape (p (q i)) (f (q i)) (j i) (hj i).le
      have e : Unary (fun i => O (q i)) (fun i => L (q i)) w (fun i => (S i).dim) :=
        ((show Unary _ _ _ _ from hi.seq (hn.reindex q)).sub hc hw).congr
          (fun i => (H i).1.symm)
      have t := Computes.packetStep (q:=S) hu hw (hi.seq (hm.reindex q)) e
        (hc.congr (fun i => (H i).2.symm)) (fun i => (Nat.sub_pos_of_lt (hj i)).trans_eq (H i).1.symm)
      apply t.congr
      intro i; simp only [S,a,Function.iterate_succ_apply']
  exact Computes.score (q:=fun i => a i (n i)) C hx hm
    (hn.congr (fun i => (Packet.trace_shape (p i) (f i) (n i) le_rfl).2.symm))

theorem volume :
    Fraction O L x (fun i => volumeOf (data (p i))) := by
  refine Fraction.congr (Fraction.sum hx (hn.pathCount hx hm hs)
    (fun i z => Packet.score (Packet.step^[n i] (Packet.start (p i) z.val))) ?_)
      (fun i => Packet.volume_paths (p i))
  intro κ q j w hw hi hc
  exact (h.pull q hi).path hw (hi.seq (hm.reindex q)) (hi.seq (hn.reindex q))
    (hs.reindex q) (hc.binary hw)

end Deck
end
end BasisSampling.Program.Tape
