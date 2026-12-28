import MaskQueries

/-! Computing the maximal tight chain directly from a word and the
independence oracle. The minimizer needs the value program but no
extra geometric or optimization oracle. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize
variable {s : ι → Instance}

lemma Computes.budgetN (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => N (s i).p) :=
  ((h.dim hx).add (h.length hx) hx).succ.succ

lemma Computes.forcedSet (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Mask O L x (fun i => forced (observed (O i)) (s i).p (j i)) := by
  apply (h.dim hx).vector hx
    (fun i k => decide (k ∈ forced (observed (O i)) (s i).p (j i)))
  intro κ p k w hw hi hc
  let a := fun t => forceZ (observed (O (p t))) (s (p t)).p (j (p t)) (k t)
  have he := hi.seq (h.reindex p)
  have hf : Values (fun t => O (p t)) (fun t => L (p t)) w a := by
    intro μ q T v hv hu ht
    exact he.forceValues (fun t => j (p t)) k ((hj.reindex p).after hi) hc q T hv hu ht
  have hb := (Unary.constant (fun t => O (p t)) hw 2).mul (he.budgetN hw) hw
  have min := hf.minimum hw (he.dim hw) hb
  apply ((Signed.constant _ hw 0).less (hf.eval hw min) hw).cong
  intro i; simp [a,forced]

lemma Computes.classLabel (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Unary O L x (fun i => label (forced (observed (O i)) (s i).p) (j i)) := by
  let M := fun i => forced (observed (O i)) (s i).p
  let C := fun i => univ.filter (fun t => M i t = M i (j i))
  have b := h.forcedSet hx j hj
  have n := h.dim hx
  have hc : Mask O L x C := by
    apply n.vector hx (fun i t => decide (t ∈ C i))
    intro κ p k w hw hi hd
    have e := (hi.seq (h.reindex p)).forcedSet hw k hd
    apply (e.equal (b.pull p hi) hw).cong
    intro i; simp [C,M]
  have he : ∀ i, (C i).Nonempty := fun i => ⟨j i,by simp [C]⟩
  exact ((b.cardinal hx).mul n hx).add (hc.least hx he) hx

theorem Computes.chainOrder (h : Computes O L x (fun i => (s i).input))
    (hx : Sized L x) :
    Positions O L x (fun i => Minimize.orderOf (observed (O i)) (s i).p) := by
  let a := fun i => label (forced (observed (O i)) (s i).p)
  have hc : Comparable O L x a := by
    intro κ p j k w hw hi hj hk
    have q := hi.seq (h.reindex p)
    exact (q.classLabel hw j hj).lt (q.classLabel hw k hk) hw
  intro κ p j w hw hi hj
  have ht := Comparable.sort (a:=a) hc (h.dim hx) p j hw hi hj
  simpa only [a,Minimize.orderOf,Vector.getElem_ofFn,Fin.eta] using ht

theorem Computes.orderPositions
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hx : Sized L x) :
    Positions (fun i => (s i).oracle) L x (fun i => (s i).order) := by
  intro κ p j w hw hi hj
  exact h.chainOrder hx p j hw hi hj

end
end BasisSampling.Program.Tape
