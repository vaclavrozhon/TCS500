import CutProgram

/-! A polynomial storage bound for every prefix of the optimization
loop. It uses the uniform bounds for the integer center and matrix
even when the separating vector is large. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid
open scoped Matrix
variable {a : ∀ i, Fin (f i) → ℤ} {E : ∀ i, Frame (f i)}
open Minimize

lemma tab_size {b : ∀ i, Fin (f i) → Bits} (hn : Short L f)
    (entry : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))),
      Sized (fun t => L (p t)) (fun t => b (p t) (j t))) :
    Sized L (fun i => tab (b i)) := by
  apply bounded_rows (l:=fun i => List.ofFn (b i))
  · simpa only [List.length_ofFn] using hn
  · let p : (Σ i, Fin (List.ofFn (b i)).length) → ι := Sigma.fst
    let j := fun t : Σ i, Fin (List.ofFn (b i)).length =>
      (⟨t.2.val,by simpa using t.2.isLt⟩ : Fin (f (p t)))
    simpa only [List.getElem_ofFn,p,j] using entry p j

lemma abs_nat_bound {z : ℤ} {m : ℕ} (h : |z| ≤ (m : ℤ)) : z.natAbs ≤ m := by
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using h)

lemma ellipse_size (hn : Short L f) (hb : Short L g)
    (he : ∀ i, Frame.Within (E i) (2^(g i))) : Sized L (fun i => ellipseWord (E i)) := by
  have hh := Small.twoPow hb
  apply sized_frame
  · apply tab_size (b:=fun i j => intWord ((E i).b j)) hn
    intro κ p j
    apply int_size
    exact (hh.reindex p).below (fun t => abs_nat_bound ((he (p t)).2.1 (j t)))
  apply sized_frame
  · apply tab_size (b:=fun i j => ivec ((E i).A j)) hn
    intro κ p j
    apply tab_size (b:=fun t k => intWord ((E (p t)).A (j t) k)) (hn.reindex p)
    intro μ q k
    apply int_size
    apply (hh.reindex (p ∘ q)).below
    intro t
    exact abs_nat_bound ((he (p (q t))).2.2 (j (q t)) (k t))
  exact (hh.below (fun i => (he i).1)).sized

lemma opt_size {F : ∀ i, Subsets (f i) → ℤ}
    (hn : Short L f) (hg : Short L (fun i => growth (f i))) (hj : Short L g) :
    Sized L (fun i => optWord (optimize (F i) (g i))) := by
  have hb : Short L (fun i => stateBits (f i) (g i)) :=
    (hn.add (.const L 1)).add (hg.mul hj)
  apply sized_frame
  · apply ellipse_size hn hb
    intro i
    rw [Minimize.first]
    exact state_bound _ _
  simpa only [Sized,setBits,List.length_ofFn] using hn
end
end BasisSampling.Program.Tape
