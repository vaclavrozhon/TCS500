import GridComparison

/-! Reading a grid digit from the saved input. Bits for a single
coordinate occur at regular offsets, most significant bit first. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
open Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary
variable {m b : ι → ℕ} {u v : ∀ i, Row (m i)}
variable {τ σ : ∀ i, (s i).Perm} {c : ∀ i, (s i).Columns}
    {V : ∀ i, (s i).AxisIndex → Row (m i)}
open Geometry.Exact.Binary.Plan
variable {D : ∀ i, Grid (m i) (b i)}
open _root_.BasisSampling.Program.Stream

def digitAt (z : Bits) (m j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if z[k*m+j]?.getD false then 1 else 0) + 2 * digitAt z m j k

lemma digit_bound (z : Bits) (m j k : ℕ) : digitAt z m j k < 2^k := by
  induction k with
  | zero => simp [digitAt]
  | succ k ih =>
    rw [digitAt,pow_succ]
    split <;> omega

lemma digit_append (z y : Bits) (m j k : ℕ) (hj : j < m) (hk : k*m ≤ z.length) :
    digitAt (z++y) m j k = digitAt z m j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    simp only [digitAt,List.getElem?_append_left (show k*m+j < z.length from by omega),ih (by omega)]

lemma decoded_digit {m : ℕ} (j : Fin m) (k : ℕ) (x : Prefix m k) :
    digitAt (history k x) m j.val k = (x j).val := by
  induction k with
  | zero => simp [digitAt]
  | succ k ih =>
    obtain ⟨⟨a,r⟩,rfl⟩ := (refineGrid m (2^k)).surjective x
    change digitAt (history (k+1) (child a r)) _ _ _ = (child a r j).val
    rw [history_next,digitAt,child_digit,digit_append _ _ _ _ _ j.isLt (history_length _).ge,ih]
    rw [List.getElem?_append_right (by rw [history_length]; omega),history_length,
      Nat.add_sub_cancel_left]
    have hr : (if unpackBit (r j) then 1 else 0) = (r j).val := by
      unfold unpackBit
      split <;> simp_all only [decide_eq_true_eq]
      omega
    simp [bitRow,j.isLt,hr]

lemma Unary.exponential (h : Unary O L x f) (hx : Sized L x) :
    Natural O L x (fun i => 2^(f i)) := by
  apply h.forValue hx (fun _ n => 2^n) _ (Small.twoPow h.short)
  · intro i j hj; exact Nat.pow_le_pow_right (by decide) hj
  · intro κ p j hj w hw hi hc hv
    apply (hv.add hv hw).congr
    intro i; simp [pow_succ,Nat.mul_two]
  · exact (Unary.constant O hx 1).binary hx

lemma Computes.digit (h : Computes O L x z) (hx : Sized L x)
    (hm : Unary O L x m) (hj : Unary O L x f) (hk : Unary O L x g) :
    Natural O L x (fun i => digitAt (z i) (m i) (f i) (g i)) := by
  apply hk.forValue hx (fun i k => digitAt (z i) (m i) (f i) k)
    ((Unary.constant O hx 0).binary hx) (Small.twoPow hk.short)
  · intro i k ht
    exact (digit_bound _ _ _ _).le.trans (Nat.pow_le_pow_right (by decide) ht)
  · intro κ p j ht w hw hi hc hv
    have pos := (hc.mul ((hm.reindex p).after hi) hw).add ((hj.reindex p).after hi) hw
    have r := (hi.seq (h.reindex p)).bitAt pos hw
    have b := Gate.pickNat r hw ((Unary.constant _ hw 1).binary hw) ((Unary.constant _ hw 0).binary hw)
    apply (b.add (hv.add hv hw) hw).congr
    intro i; simp [digitAt,two_mul]

lemma Computes.digits {d : ∀ i, Prefix (m i) (f i)}
    (h : Computes O L x (fun i => history (f i) (d i)))
    (hm : Unary O L x m) (hf : Unary O L x f) :
    Digits O L x d := by
  intro κ p j w hw hi hc
  apply ((hi.seq (h.reindex p)).digit hw ((hm.reindex p).after hi) hc ((hf.reindex p).after hi)).congr
  intro i
  exact decoded_digit _ _ _
end
end BasisSampling.Program.Tape
