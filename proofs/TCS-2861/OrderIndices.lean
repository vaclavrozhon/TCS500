import OrdinaryProgram

/-! Addressing exponentially many candidate orders. Their count fits
the larger time budget. Index arithmetic uses binary integers while
the loop over all indices uses a unary counter. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Natural.power (h : Natural O L x f) (k : Unary O L x g) (hx : Sized L x) :
    Natural O L x (fun i => f i ^ g i) := by
  have he := Small.twoPow (Short.mul h.small k.short)
  apply k.forValue hx (fun i j => f i ^ j) _ he
  · intro i j hj
    have le := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=f i)).le j
    rw [←pow_mul] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj))
  · intro κ p j hj w hw hi hc hv
    exact (hv.times ((h.reindex p).after hi) hw).congr (by intro i; rw [pow_succ])
  · exact Natural.const O hx 1

def Instance.allowance (s : Instance) := 2^((s.input.length+2)^2)
abbrev Instance.slotsCount (s : Instance) := s.n^s.n
abbrev Instance.Index (s : Instance) := Fin s.slotsCount

lemma Instance.slotsBound (s : Instance) : s.slotsCount ≤ s.allowance := by
  have h : s.n ≤ s.input.length+2 := (Rare.dimension_le s.p).trans (Nat.le_add_right _ _)
  have he := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=s.n)).le s.n
  rw [←pow_mul,←sq] at he
  exact he.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _))

lemma Computes.numberOfSlots
    (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance)) :
    Unary O L x (fun i => (s i).slotsCount) := by
  have n := h.dim hx
  exact Computes.smallNat ((n.binary hx).power n hx) hx (hs.below (fun i => (s i).slotsBound))

lemma Unary.unpackDigit {j : ∀ i, Fin (f i)} {k : ∀ i, Fin (g i ^ f i)}
    (hn : Unary O L x g) (hx : Sized L x)
    (hj : Unary O L x (fun i => (j i).val)) (hk : Natural O L x (fun i => (k i).val)) :
    Unary O L x (fun i => (finFunctionFinEquiv.symm (k i) (j i)).val) := by
  have b := hn.binary hx
  have t := (hk.div (b.power hj hx) hx).mod b hx
  apply Computes.smallNat _ hx (hn.short.below (fun i => (finFunctionFinEquiv.symm (k i) (j i)).isLt.le))
  exact t

lemma Gate.implies {a b : ι → Bool} (h : Gate O L x a) (k : Gate O L x b) (hx : Sized L x) :
    Gate O L x (fun i => !a i || b i) := h.two k hx (fun l r => !l || r)
end
end BasisSampling.Program.Tape
