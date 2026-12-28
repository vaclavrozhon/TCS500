import IndexedFields

/-! Storage of signed and rational values in tables and loop states. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def intWord (a : ℤ) := decide (a < 0) :: bin a.natAbs
def ratWord (a : ℚ) := frame (intWord a.num) (bin a.den)

variable {a : ι → ℤ} {b : ι → ℚ}

lemma Signed.word (h : Signed O L x a) (hx : Sized L x) :
    Computes O L x (fun i => intWord (a i)) := Computes.push h.1 hx h.2

lemma Computes.integer (h : Computes O L x (fun i => intWord (a i))) :
    Signed O L x a := ⟨h.head,h.uncons⟩

lemma Fraction.word (h : Fraction O L x b) (hx : Sized L x) :
    Computes O L x (fun i => ratWord (b i)) := (h.1.word hx).pair h.2 hx

lemma Computes.fraction (h : Computes O L x (fun i => ratWord (b i))) :
    Fraction O L x b := ⟨h.left.integer,h.right⟩

lemma int_size (h : Small L (fun i => (a i).natAbs)) :
    Sized L (fun i => intWord (a i)) := Short.add h.sized (.const _ 1)

lemma rat_size (hn : Small L (fun i => (b i).num.natAbs))
    (hd : Small L (fun i => (b i).den)) : Sized L (fun i => ratWord (b i)) :=
  sized_frame (int_size hn) hd.sized

lemma Signed.pull (h : Signed O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  ⟨hi.seq (Computes.reindex h.1 p), (h.2.reindex p).after hi⟩

lemma Fraction.pull (h : Fraction O L x b) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Fraction (fun i => O (p i)) (fun i => L (p i)) w (fun i => b (p i)) :=
  ⟨h.1.pull p hi,(h.2.reindex p).after hi⟩
end
end BasisSampling.Program.Tape
