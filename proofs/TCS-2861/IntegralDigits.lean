import RowStore

/-! Address arithmetic for the summands of the rational integral. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

lemma Natural.radixSize (hm : Unary O L x m) (hk : Unary O L x k) (hx : Sized L x) :
    Natural O L x (fun i => radix (m i) (k i)) :=
  (Natural.const O hx 2).times ((hm.succ.binary hx).times (hk.exponential hx) hx) hx

lemma digit_zero (a : Fin 2) : decide (a.val = 0) = decide (a = 0) := by
  fin_cases a <;> rfl

namespace Natural
variable (hz : Natural O L x f) (hm : Unary O L x m) (hk : Unary O L x k) (hx : Sized L x)
include hz hm hk hx

lemma blockId : Natural O L x (fun i => (block (m i) (k i) (f i)).val) :=
  hz.mod (radixSize hm hk hx) hx

lemma side : Gate O L x (fun i => decide (orient (m i) (k i) (f i) = 0)) := by
  have H := (hm.succ.binary hx).times (hk.exponential hx) hx
  have t : Natural O L x (fun i => (orient (m i) (k i) (f i)).val) :=
    (hz.blockId hm hk hx).div H hx
  apply (t.equal (Natural.const O hx 0) hx).cong
  intro i
  exact digit_zero (orient (m i) (k i) (f i))

lemma lowPart : Natural O L x (fun i => ((block (m i) (k i) (f i)).modNat).val) :=
  (hz.blockId hm hk hx).mod ((hm.succ.binary hx).times (hk.exponential hx) hx) hx

lemma rowId : Unary O L x (fun i => (Compute.address (m i) (k i) (f i)).val) := by
  have t : Natural O L x (fun i => (Compute.address (m i) (k i) (f i)).val) :=
    (hz.lowPart hm hk hx).div (hk.exponential hx) hx
  exact t.smallNat hx (hm.succ.short.below (fun i => (Compute.address _ _ _).isLt.le))

lemma useFlag (j : ∀ i, Fin (k i)) (hj : Unary O L x (fun i => (j i).val)) :
    Gate O L x (fun i => decide (flags (m i) (k i) (f i) (j i) = 0)) := by
  let c := fun i => (block (m i) (k i) (f i)).modNat.modNat
  have u : Natural O L x (fun i => (c i).val) := (hz.lowPart hm hk hx).mod (hk.exponential hx) hx
  have t := (Unary.constant O hx 2).unpackDigit (k:=c) (j:=j) hx hj u
  apply (t.equal (Unary.constant O hx 0) hx).cong
  intro i
  exact digit_zero (flags (m i) (k i) (f i) (j i))

end Natural
end
end BasisSampling.Program.Tape
