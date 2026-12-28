import IntegerTables

/-! Products of matrices and vectors. Each complete dot product
is obtained by tabulating its terms and summing the stored values. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a b : ∀ i, Fin (f i) → ℤ} {A B : ∀ i, Mat (f i)}

lemma Matrices.column (h : Matrices O L x A) (hx : Sized L x) (hn : Unary O L x f)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Vec O L x (fun i k => A i k (j i)) := by
  apply Vec.make hx hn
  intro κ p k w hw hi hc
  exact (h.pull p hi).get hw k (fun t => j (p t)) hc ((hj.reindex p).after hi)

lemma Vec.dot (h : Vec O L x a) (k : Vec O L x b) (hx : Sized L x)
    (hn : Unary O L x f) : Signed O L x (fun i => a i ⬝ᵥ b i) := by
  have t : Vec O L x (fun i j => a i j * b i j) := by
    apply Vec.make hx hn
    intro κ p j w hw hi hc
    exact ((h.pull p hi).get hw j hc).mul ((k.pull p hi).get hw j hc) hw
  exact t.sum hx hn

lemma Matrices.mulVec (h : Matrices O L x A) (k : Vec O L x a) (hx : Sized L x)
    (hn : Unary O L x f) : Vec O L x (fun i => A i *ᵥ a i) := by
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  exact ((h.pull p hi).row hw j hc).dot (k.pull p hi) hw ((hn.reindex p).after hi)

lemma Matrices.vecMul (h : Matrices O L x A) (k : Vec O L x a) (hx : Sized L x)
    (hn : Unary O L x f) : Vec O L x (fun i => a i ᵥ* A i) := by
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  have n := (hn.reindex p).after hi
  exact (k.pull p hi).dot ((h.pull p hi).column hw n j hc) hw n

lemma Matrices.mul (h : Matrices O L x A) (k : Matrices O L x B) (hx : Sized L x)
    (hn : Unary O L x f) : Matrices O L x (fun i => A i * B i) := by
  apply Matrices.make hx hn
  intro κ p j l w hw hi hc hd
  have n := (hn.reindex p).after hi
  exact ((h.pull p hi).row hw j hc).dot ((k.pull p hi).column hw n l hd) hw n

lemma Matrices.unit (O : ι → Oracle) (hx : Sized L x) (hn : Unary O L x f) :
    Matrices O L x (fun i => (1 : Mat (f i))) := by
  apply Matrices.make hx hn
  intro κ p j l w hw hi hc hd
  apply ((hc.equal hd hw).pickInt hw (Signed.constant _ hw 1) (Signed.constant _ hw 0)).congr
  intro t; simp [Matrix.one_apply,Fin.val_inj]
end
end BasisSampling.Program.Tape
