import TargetProgram

/-! From a procedure for the exact transition probability of any
ordered pair to a common denominator and integer transition counts. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact

def Instance.rate (s : Instance) (i j : s.Perm) :=
  fractions s.hm s.hp s.chain s.base s.basisFrame s.good.1 (i,j)

lemma Instance.denominator_eq (s : Instance) :
    (∏ i : s.Perm, ∏ j : s.Perm, (s.rate i j).den) = s.transition.B := by
  let f := fractions s.hm s.hp s.chain s.base s.basisFrame s.good.1
  exact (Fintype.prod_prod_type (fun z => (f z).den)).symm

def Rates (s : ι → Instance) (L : ι → ℕ) (x : ι → Bits) :=
  ∀ {κ : Type} (p : κ → ι) (a b : ∀ t, (s (p t)).Perm) {w : κ → Bits},
    Sized (fun i => L (p i)) w →
    Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
    Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (a i).val) →
    Positions (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (b i).val) →
    Fraction (fun i => (s (p i)).oracle) (fun i => L (p i)) w
      (fun i => (s (p i)).rate (a i) (b i))

namespace Rates
variable (r : Rates s L x)
include r

lemma pull (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i))) :
    Rates (fun i => s (p i)) (fun i => L (p i)) w := by
  intro μ q a b z hz he ha hb
  exact r (p ∘ q) a b hz (he.seq (hi.reindex q)) ha hb

lemma common (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input))
    (hx : Sized L x) (hs : Short L (fun i => (s i).allowance)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).transition.B) := by
  have he : Natural (fun i => (s i).oracle) L x
      (fun i => ∏ a : (s i).Perm, ∏ b : (s i).Perm, ((s i).rate a b).den) := by
    apply h.orderProduct hx hs
    intro κ p a w hw hi ha
    apply (hi.seq (h.reindex p)).orderProduct hw (hs.reindex p)
    intro μ q b z hz hu hb
    exact (r (p ∘ q) (fun i => a (q i)) b hz (hu.seq (hi.reindex q)) (ha.pull q hu) hb).2
  exact he.congr (fun i => (s i).denominator_eq)

lemma numerator (hx : Sized L x)
    (hd : Natural (fun i => (s i).oracle) L x (fun i => (s i).transition.B))
    (a b : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val))
    (hb : Positions (fun i => (s i).oracle) L x (fun i => (b i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).transition.w (a i) (b i)) := by
  have u := r id a b hx (Computes.refl _ hx) ha hb
  exact (u.1.pos hx).times (hd.div u.2 hx) hx

end Rates
end
end BasisSampling.Program.Tape
