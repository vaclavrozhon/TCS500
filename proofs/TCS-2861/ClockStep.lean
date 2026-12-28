import Machine
/-! One-step laws for the official finite clocks. Every transition uses
a fresh random bit, including deterministic transitions and halting. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section

abbrev Oracle := Bits → Bool
variable {M : OracleTM}

def snapshot (s : OState M) := fun j => s.tape j (s.heads j)

def putPort (O : Oracle) (s : OState M) (op : Port) : OState M :=
  match op with
  | .wait => s
  | .emit b => {s with output := b :: s.output}
  | .queryBit b => {s with pending := b :: s.pending}
  | .submit => {s with pending := [],reply := O s.pending.reverse}

def tick (O : Oracle) (s : OState M) (b : Bool) : Option (OState M) :=
  match M.step s.q (snapshot s) s.reply b with
  | none => none
  | some (q,w,m,op) =>
    some (putPort O
      ⟨q, fun i => Function.update (s.tape i) (s.heads i) (w i),
       fun i => shift (s.heads i) (m i),s.pending,s.reply,s.output⟩ op)

def trace (O : Oracle) (s : OState M) : Traces := fun t r => oRun M O t r s

lemma run_tick (O : Oracle) (s : OState M) {t : ℕ} (u : Cube (t+1)) :
    trace O s (t+1) u = match tick O s (u 0) with
      | none => some s.output.reverse
      | some v => trace O v t (fun i => u i.succ) := by
  unfold trace tick snapshot
  rw [oRun]
  cases M.step s.q (fun j => s.tape j (s.heads j)) s.reply (u 0) with
  | none => rfl
  | some v => rcases v with ⟨q,w,m,op⟩; cases op <;> rfl

lemma avg_split {t : ℕ} (f : Cube (t+1) → ℝ) :
    avg f = (avg (fun r : Cube t => f (Fin.cons true r)) +
              avg (fun r : Cube t => f (Fin.cons false r))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  change ((∑ r : Cube t, f (Fin.cons true r)) +
    (∑ r : Cube t, f (Fin.cons false r))) / (2^t*2) = _
  rw [← add_div,div_div]

lemma avg_const (t : ℕ) (c : ℝ) : avg (fun _ : Cube t => c) = c := by
  simp [avg, Cube]

abbrev Test := Option Bits

def fee : Test → ℝ
  | none => 1
  | some _ => 0

def prize (w : Bits) : Test → ℝ
  | none => 0
  | some y => if w = y then 1 else 0

def val (O : Oracle) (s : OState M) (t : ℕ) : Test → ℝ
  | none => ∑ j ∈ range t, (1 - done (trace O s) j)
  | some y => hit (trace O s) t y

@[simp] lemma val_zero (O : Oracle) (s : OState M) (z : Test) : val O s 0 z = 0 := by
  cases z <;> simp [val,hit,trace,oRun,avg]

@[simp] lemma done_zero (O : Oracle) (s : OState M) : done (trace O s) 0 = 0 := by
  simp [done,trace,oRun,avg]

lemma val_step {O : Oracle} {s : OState M} {v : Bool → OState M}
    (h : ∀ b, tick O s b = some (v b)) (t : ℕ) (z : Test) :
    val O s (t+1) z = fee z + (val O (v true) t z + val O (v false) t z) / 2 := by
  have he (k : ℕ) (b : Bool) (u : Cube k) :
      trace O s (k+1) (Fin.cons b u) = trace O (v b) k u := by
    rw [run_tick]
    simp [h]
  cases z with
  | some y =>
    simp only [val,fee,zero_add,hit]
    rw [avg_split]
    simp only [he]
  | none =>
    have hd (k : ℕ) : done (trace O s) (k+1) =
        (done (trace O (v true)) k + done (trace O (v false)) k)/2 := by
      unfold done
      rw [avg_split]
      simp only [he]
    simp only [val,fee]
    rw [sum_range_succ',done_zero,sub_zero,add_comm,← sum_add_distrib,sum_div]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hd]; ring

lemma val_halt {O : Oracle} {s : OState M}
    (h : ∀ b, tick O s b = none) (t : ℕ) (z : Test) :
    val O s (t+1) z = fee z + prize s.output.reverse z := by
  have he (k : ℕ) (u : Cube (k+1)) : trace O s (k+1) u = some s.output.reverse := by
    rw [run_tick,h]
  cases z with
  | none =>
    simp only [val,fee,prize,sum_range_succ',done_zero]
    have hd (k : ℕ) : done (trace O s) (k+1) = 1 := by
      unfold done
      simp only [he,Option.isSome_some, ↓reduceIte,avg_const]
    simp [hd]
  | some y =>
    simp only [val,fee,prize,hit,he,Option.some.injEq,avg_const,zero_add]

lemma nonneg_fee (z : Test) : 0 ≤ fee z := by cases z <;> simp [fee]
lemma nonneg_prize (w : Bits) (z : Test) : 0 ≤ prize w z := by
  cases z with
  | none => exact le_rfl
  | some _ => simp [prize]; split <;> norm_num

end
end BasisSampling.Program
