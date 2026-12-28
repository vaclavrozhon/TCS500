import UpdateMatrix

/-! Encoding and updating an ellipsoid on the tapes. All state
components are explicit. In particular, accessing an entry in a new
matrix cannot trigger the recomputation of earlier matrix products. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}

def ellipseWord {n : ℕ} (T : Frame n) :=
  frame (ivec T.b) (frame (imat T.A) (bin T.d))

def Ellipse (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (E : ∀ i, Frame (f i)) :=
  Vec O L x (fun i => (E i).b) ∧ Matrices O L x (fun i => (E i).A) ∧
  Natural O L x (fun i => (E i).d)

namespace Ellipse

lemma word (h : Ellipse O L x E) (hx : Sized L x) :
    Computes O L x (fun i => ellipseWord (E i)) :=
  Computes.pair h.1 (Computes.pair h.2.1 h.2.2 hx) hx

lemma decode (h : Computes O L x (fun i => ellipseWord (E i))) :
    Ellipse O L x E := ⟨h.left,h.right.left,h.right.right⟩

lemma pull (h : Ellipse O L x E) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Ellipse (fun i => O (p i)) (fun i => L (p i)) w (fun i => E (p i)) :=
  ⟨h.1.pull p hi,h.2.1.pull p hi,(h.2.2.reindex p).after hi⟩

lemma init (O : ι → Oracle) (hx : Sized L x) (hn : Unary O L x f) :
    Ellipse O L x (fun i => Frame.start (f i)) := by
  refine ⟨?_,?_,Natural.const O hx 1⟩
  · apply Vec.make hx hn
    intro κ p j w hw hi hc
    exact Signed.constant _ hw 0
  · have u := Matrices.unit O hx hn
    have d := (hn.binary hx).cast hx
    apply Matrices.make hx hn
    intro κ p j k w hw hi hc hd
    apply ((d.pull p hi).mul ((u.pull p hi).get hw j k hc hd) hw).congr
    intro i; simp only [Frame.start,Matrix.smul_apply,smul_eq_mul]

lemma move (h : Ellipse O L x E) (hx : Sized L x) (hn : Unary O L x f)
    (ha : Vec O L x a) : Ellipse O L x (fun i => (E i).next (a i)) := by
  have hw : Vec O L x (fun i => (E i).normal (a i)) := h.2.1.vecMul ha hx hn
  have hf := (hn.factorE hx).binary hx
  have hs := ((hn.strideE hx).binary hx).cast hx
  have hv := h.2.1.mulVec (hw.rounded hx hn) hx hn
  refine ⟨?_,h.2.1.mul (hw.rankUpdate hx hn) hx hn,h.2.2.times hf hx⟩
  apply Vec.make hx hn
  intro κ p j w hz hi hc
  have u := ((hf.cast hx).pull p hi).mul ((h.1.pull p hi).get hz j hc) hz
  have v := (hs.pull p hi).mul ((hv.pull p hi).get hz j hc) hz
  apply (u.sub v hz).congr
  intro i
  simp only [Frame.next,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

end Ellipse
end
end BasisSampling.Program.Tape
