import CommonDenominator

/-! Computing integer submodular values. An arbitrary subset is
presented by its membership mask. No extra access to ranks or to the
rational vector is assumed. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize
variable {s : ι → Instance} {S : ∀ i, Subsets (s i).n}

lemma Computes.mass (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Mask O L x S) :
    Signed O L x (fun i => ∑ j ∈ S i, scaled (s i).p j) := by
  let a := fun i j => if j ∈ S i then scaled (s i).p j else 0
  have t : Table O L x (fun i j => intWord (a i j)) := by
    apply Table.make hx (h.dim hx)
    intro κ p j w hw hi hc
    have mb := (hs.pull p hi).mem hw j hc
    have val := (hi.seq (h.reindex p)).scaledEntry hw j hc
    apply ((mb.pickInt hw val (Signed.constant _ hw 0)).word hw).congr
    intro i; simp [a]
  apply (t.sumInt hx (h.dim hx)).congr
  intro i; simp [a,sum_ite_mem]

lemma Computes.slack (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Mask O L x S) :
    Signed O L x (fun i => slackZ (observed (O i)) (s i).p (S i)) :=
  (((h.common hx).cast hx).mul (hs.rank hx) hx).sub (h.mass hx hs) hx

lemma Computes.force (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Mask O L x S) (j k : ∀ i, Fin (s i).n)
    (hj : Unary O L x (fun i => (j i).val)) (hk : Unary O L x (fun i => (k i).val)) :
    Signed O L x (fun i => forceZ (observed (O i)) (s i).p (j i) (k i) (S i)) := by
  have zero := Signed.constant O hx 0
  have one := Signed.constant O hx 1
  have a := (hs.mem hx j hj).pickInt hx zero one
  have b := (hs.mem hx k hk).pickInt hx one zero
  have e := ((h.common hx).cast hx).mul (a.add b hx) hx
  apply ((h.slack hx hs).add e hx).congr
  intro i; simp only [forceZ,decide_eq_true_eq]

end
end BasisSampling.Program.Tape
