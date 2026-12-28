import SeparationProgram

/-! Sorting a secondary key within the blocks determined by the
computed chain. The same program handles subset indicators in a
pivot and the ranks of affine forms during a walk. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

def sectionNumber (s : Instance) (j : Fin s.n) :=
  sectionOf (cutsZ (independence s.I) s.p s.order) (s.order j).val

namespace Computes
variable (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
include h hx

lemma blockNumber (j : ∀ i, Fin (s i).n) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => sectionNumber (s i) (j i)) := by
  have t := h.orderPositions hx id j hx (Computes.refl _ hx) hj
  apply (h.cutCount hx t).congr
  intro i
  rw [sectionNumber,cuts_eq (s i).hm (independence_ok (s i).I)]
  rfl

lemma byBlocks {α : ι → Type} [∀ i, LinearOrder (α i)]
    (a : ∀ i, Fin (s i).n → α i)
    (u : Comparable (fun i => (s i).oracle) L x a) :
    Positions (fun i => (s i).oracle) L x (fun i =>
      (sortKey (s i).hm (independence_ok (s i).I) (s i).p (s i).order (a i)).val) := by
  let b := fun i j => toLex (sectionNumber (s i) j,a i j)
  have he : Comparable (fun i => (s i).oracle) L x b := by
    intro κ p j k w hw hi hj hk
    have e := hi.seq (h.reindex p)
    have l := e.blockNumber hw j hj
    have r := e.blockNumber hw k hk
    have t := u p j k hw hi hj hk
    apply (Gate.three (l.lt r hw) (l.equal r hw) t hw (fun i j k => i || (j && k))).cong
    intro i
    simp [b,Prod.Lex.toLex_lt_toLex]
  intro κ p j w hw hi hj
  exact Comparable.sort (a:=b) he (h.dim hx) p j hw hi hj

lemma markedPositions {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Positions (fun i => (s i).oracle) L x (fun i =>
      (markOrder (s i).hm (independence_ok (s i).I) (s i).p (s i).order (S i)).val) := by
  apply h.byBlocks hx (fun i j => if j ∈ S i then (0:ℕ) else 1)
  intro κ p j k w hw hi hj hk
  have r := hs.pull p hi
  apply ((r.mem hw j hj).two (r.mem hw k hk) hw (fun a b => a && !b)).cong
  intro i
  by_cases a : j i ∈ S (p i) <;> by_cases b : k i ∈ S (p i) <;> simp [a,b]
end Computes
end
end BasisSampling.Program.Tape
