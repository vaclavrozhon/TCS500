import TallyProgram

/-! Computing the width of the exact correction trial and the
weight of any one outcome. Counting the failed powers of two also
covers a table of total weight one, when no bits are needed. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

lemma Natural.ceiling (u : Natural O L x f) (hx : Sized L x) :
    Unary O L x (fun i => Nat.clog 2 (f i)) := by
  let A := fun i => range (Nat.clog 2 (f i))
  have hs : ∀ i, A i ⊆ range ((f i).log2+1) :=
    fun i => range_mono (Nat.clog_le_of_le_pow Nat.lt_log2_self.le)
  have he : Unary O L x (fun i => (A i).card) := by
    apply (u.width hx).filtered hx A hs
    intro κ p j w hw hi hc
    apply ((hc.exponential hw).less ((u.reindex p).after hi) hw).cong
    intro i
    simp [A,Nat.lt_clog_iff_pow_lt (show 1 < 2 by decide)]
  exact he.congr (fun _ => card_range _)

lemma Instance.totalSize (s : Instance) :
    s.repairTable.size = targetMass s.I s.p s.order * s.normalizer := by
  unfold repairTable Chain.table
  rw [size_asTable]
  simp only [Chain.size,Chain.common,one_mul,normalizer,rounds]

namespace Rates
variable (r : Rates s L x)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (hs : Short L (fun i => (s i).allowance))
include r h hx hs

lemma size :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).repairTable.size) :=
  ((h.totalTarget hx hs).times (r.normalizer h hx hs) hx).congr
    (fun i => (s i).totalSize.symm)

theorem bits :
    Unary (fun i => (s i).oracle) L x (fun i => (s i).repairTable.bits) :=
  (r.size h hx hs).ceiling hx

theorem weight (a : ∀ i, (s i).Perm)
    (ha : Positions (fun i => (s i).oracle) L x (fun i => (a i).val)) :
    Natural (fun i => (s i).oracle) L x (fun i => (s i).repairTable.w (a i)) := by
  have P := (h.precision hx).exponential hx
  have D := r.normalizer h hx hs
  have M := h.totalTarget hx hs
  have u := h.omitFactor hx hs a ha
  have v := h.tallyGet (f:=fun i => (s i).rounds) hx hs (r.tallyRun h hx hs) a ha
  have left := (P.times D hx).times u hx
  have right := ((P.sub (Natural.const _ hx 1) hx).times M hx).times v hx
  apply (left.sub right hx).congr
  intro i
  change _ = (s i).transition.weights (precise (s i).input) (a i)
  simp only [Chain.weights,BitsDraw.remaining,Chain.common,one_mul,Instance.normalizer,
    Instance.rounds,Instance.tally]
end Rates
end
end BasisSampling.Program.Tape
