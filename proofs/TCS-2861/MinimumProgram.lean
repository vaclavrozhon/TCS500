import StateLength

/-! Running the submodular minimizer. The time bound is uniform
over all dimensions, objectives and value oracles with the supplied
programs. Correctness is inherited from the integer ellipsoid proof. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize
variable {F : ∀ i, Subsets (f i) → ℤ}

lemma Unary.passes (hn : Unary O L x f) (hb : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => rounds (f i) (scale (f i) (g i))) := by
  have n := ((hn.add hb hx).succ.succ.add hn hx).succ
  have r := (Unary.constant O hx 32).mul (hn.pow hx 5) hx
  exact r.mul (n.mul hn hx).succ hx

lemma Values.run (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (ht : Unary O L x g) :
    Computes O L x (fun i => optWord (optimize (F i) (g i))) := by
  apply ht.forNat hx (fun i j => optWord (optimize (F i) j))
  · exact ((Ellipse.init O hx hn).word hx).pair (Mask.empty hn hx) hx
  · intro κ p j hj
    exact opt_size (F:=fun t => F (p t)) (hn.short.reindex p)
      ((hn.growthE hx).short.reindex p) ((ht.short.reindex p).below hj)
  · intro κ p j _ w hw hi hc hs
    let z := fun i => optimize (F (p i)) (j i)
    have he : Ellipse (fun t => O (p t)) (fun t => L (p t)) w (fun t => (z t).1) :=
      Ellipse.decode hs.left
    have hm : Mask (fun t => O (p t)) (fun t => L (p t)) w (fun t => (z t).2) := hs.right
    exact Values.update (F:=fun t => F (p t)) (h.pull p hi) hw ((hn.reindex p).after hi) he hm

lemma minimized {n : ℕ} (u : Subsets n → ℤ) (b : ℕ) :
    Minimize.minimize u b = (optimize u (rounds n (scale n b))).2 := by
  have hh := iterate_eq u (rounds n (scale n b)) 0
  rw [zero_add] at hh
  unfold Minimize.minimize
  rw [show (freeze (Frame.start n),(∅:Subsets n)) = Minimize.save (optimize u 0) from rfl,hh]
  rfl

theorem Values.minimum (h : Values O L x F) (hx : Sized L x) (hn : Unary O L x f)
    (hb : Unary O L x g) : Mask O L x (fun i => Minimize.minimize (F i) (g i)) := by
  apply (h.run hx hn (hn.passes hb hx)).right.congr
  intro i
  exact congrArg setBits (minimized _ _).symm

end
end BasisSampling.Program.Tape
