import ValueProgram

/-! Indexed access and tabulation for integer vectors and matrices
whose dimension is part of the input. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid

def ivec {n : ℕ} (a : Fin n → ℤ) := tab (fun j => intWord (a j))
def imat {n : ℕ} (A : Mat n) := tab (fun j => ivec (A j))
def Vec (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (a : ∀ i, Fin (f i) → ℤ) :=
  Computes O L x (fun i => ivec (a i))
def Matrices (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits)
    {f : ι → ℕ} (A : ∀ i, Mat (f i)) :=
  Computes O L x (fun i => imat (A i))

variable {a : ∀ i, Fin (f i) → ℤ} {A : ∀ i, Mat (f i)}

lemma Vec.pull (h : Vec O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Vec (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  hi.seq (Computes.reindex h p)

lemma Matrices.pull (h : Matrices O L x A) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Matrices (fun i => O (p i)) (fun i => L (p i)) w (fun i => A (p i)) :=
  hi.seq (Computes.reindex h p)

lemma Vec.get (h : Vec O L x a) (hx : Sized L x) (j : ∀ i, Fin (f i))
    (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => a i (j i)) :=
  (Table.read (a:=fun i j => intWord (a i j)) h hx j hj).integer

lemma Vec.sum (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Signed O L x (fun i => ∑ j, a i j) :=
  Table.sumInt (a:=a) h hx hn

lemma Matrices.row (h : Matrices O L x A) (hx : Sized L x) (j : ∀ i, Fin (f i))
    (hj : Unary O L x (fun i => (j i).val)) : Vec O L x (fun i => A i (j i)) :=
  Table.read (a:=fun i j => ivec (A i j)) h hx j hj

lemma Matrices.get (h : Matrices O L x A) (hx : Sized L x)
    (j k : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val))
    (hk : Unary O L x (fun i => (k i).val)) :
    Signed O L x (fun i => A i (j i) (k i)) :=
  (h.row hx j hj).get hx k hk

lemma Vec.make (hx : Sized L x) (hn : Unary O L x f)
    (read : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Vec O L x a := by
  apply Table.make (a:=fun i j => intWord (a i j)) hx hn
  intro κ p j w hw hi hc
  exact (read p j hw hi hc).word hw

lemma Matrices.make (hx : Sized L x) (hn : Unary O L x f)
    (read : ∀ {κ : Type} (p : κ → ι) (j k : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (k i).val) →
      Signed (fun i => O (p i)) (fun i => L (p i)) w (fun i => A (p i) (j i) (k i))) :
    Matrices O L x A := by
  apply Table.make (a:=fun i j => ivec (A i j)) hx hn
  intro κ p j w hw hi hc
  apply Vec.make (a:=fun t => A (p t) (j t)) hw ((hn.reindex p).after hi)
  intro μ q k v hv hu hd
  exact read (p ∘ q) (fun t => j (q t)) k hv (hu.seq (hi.reindex q)) ((hc.reindex q).after hu) hd
end
end BasisSampling.Program.Tape
