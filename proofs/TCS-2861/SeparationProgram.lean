import ColumnDet

/-! Running the integer separation test and finding a minimizing
subset. The computation has access to the current columns, the
input word and the original independence oracle. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

lemma Signed.abs {a : ι → ℤ} (h : Signed O L x a) (hx : Sized L x) :
    Signed O L x (fun i => |a i|) :=
  (h.2.cast hx).congr (fun _ => Int.natCast_natAbs _)

lemma Computes.iterations (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => 3*N (s i).p ^ 2) :=
  (Unary.constant O hx 3).mul ((h.budgetN hx).pow hx 2) hx

lemma Computes.pivotBudget (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => budget (s i).p) :=
  ((h.iterations hx).add ((Unary.constant O hx 2).mul (h.budgetN hx) hx) hx).succ.succ

namespace StoredColumns
variable (v : StoredColumns (fun i => (s i).oracle) L x c)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (a : ∀ i, (s i).AxisIndex) (ha : Unary (fun i => (s i).oracle) L x (fun i => (a i).val))
include v h hx ha

lemma replaceDet {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Signed (fun i => (s i).oracle) L x (fun i =>
      detZ (replaced (independence (s i).I) (s i).base (c i) (a i) (S i))) := by
  have b := v.factor h hx a ha
  apply h.zdet hx
  intro κ p j k w hw hi hj hk
  have e := hi.seq (h.reindex p)
  have old := (v.pull p hi).entry e hw j k hj hk
  have r := Positions.rayValue (τ:=fun t => (s (p t)).base) (e.orderPositions hw) hw
    (hs.pull p hi) j hj
  have eq := hk.equal ((ha.reindex p).after hi) hw
  apply (eq.pickInt hw (r.mul (b.pull p hi) hw) old).congr
  intro i
  rw [replaced,Matrix.updateCol_apply]
  by_cases he : k i = a (p i)
  · rw [if_pos he,if_pos (decide_eq_true (congrArg Subtype.val he))]
  · rw [if_neg he,if_neg (fun ht => he (Subtype.ext (of_decide_eq_true ht)))]

lemma testValue {b : ι → ℤ} (hb : Signed (fun i => (s i).oracle) L x b)
    {S : ∀ i, Subsets (s i).n} (hs : Mask (fun i => (s i).oracle) L x S) :
    Signed (fun i => (s i).oracle) L x (fun i =>
      testZ (independence (s i).I) (s i).base (c i) (a i) (b i) (S i)) := by
  have l := (Signed.constant _ hx 2).mul ((v.determinant h hx).abs hx) hx
  have r := hb.mul ((h.common hx).cast hx) hx
  exact (l.mul (h.slack hx hs) hx).sub (r.mul (v.replaceDet h hx a ha hs) hx) hx

theorem minimizingSet {b : ι → ℤ} (hb : Signed (fun i => (s i).oracle) L x b) :
    Mask (fun i => (s i).oracle) L x (fun i =>
      witness (independence (s i).I) (s i).base (c i) (a i) (b i)) := by
  have ht : Values (fun i => (s i).oracle) L x (fun i =>
      testZ (independence (s i).I) (s i).base (c i) (a i) (b i)) := by
    intro κ p S w hw hi hs
    exact (v.pull p hi).testValue (hi.seq (h.reindex p)) hw (fun i => a (p i))
      ((ha.reindex p).after hi) (hb.pull p hi) hs
  exact ht.minimum hx (h.dim hx) (h.pivotBudget hx)

end StoredColumns
end
end BasisSampling.Program.Tape
