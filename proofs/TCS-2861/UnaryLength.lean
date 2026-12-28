import AppendWords

/-! Small natural numbers can be written as runs of zeros. The
run length can be obtained from any word by visiting each bit, and
two runs are added by concatenation. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

open Rare

def Unary (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) (f : ι → ℕ) :=
  Computes O L x (fun i => marks (f i))

lemma Unary.short (h : Unary O L x f) : Short L f := by
  have hh := Computes.size h
  simpa only [Sized,marks,List.length_replicate] using hh

lemma Unary.constant (O : ι → Oracle) (hx : Sized L x) (c : ℕ) :
    Unary O L x (fun _ => c) :=
  Computes.constant O hx (marks c)

lemma Unary.add (h : Unary O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Unary O L x (fun i => f i + g i) := by
  apply (Computes.append h k hx).congr
  intro i
  simp only [marks,List.replicate_add]

lemma Unary.succ (h : Unary O L x f) : Unary O L x (fun i => f i + 1) :=
  Computes.cons h false

lemma Computes.length (h : Computes O L x y) (hx : Sized L x) :
    Unary O L x (fun i => (y i).length) := by
  let s := fun (_ : ι) (j : ℕ) => marks j
  have hd : Sized L (fun i => s i (y i).length) := by
    simpa only [Sized,s,marks,List.length_replicate] using h.size
  have hs : Sized (fun j : Steps y => L j.1) (fun j => s j.1 j.2.val) := by
    refine (Short.reindex h.size (fun j : Steps y => j.1)).below ?_
    intro j
    simp only [s,marks,List.length_replicate]
    exact j.2.isLt.le
  apply h.consume hx s (Computes.constant O hx []) hs hd
  have hp : Sized (fun j : Steps y => L j.1)
      (fun j => pending y s j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex h.size Sigma.fst).below (fun j => by simp)
  exact (Computes.refl (fun j : Steps y => O j.1) hp).right.cons false
end
end BasisSampling.Program.Tape
