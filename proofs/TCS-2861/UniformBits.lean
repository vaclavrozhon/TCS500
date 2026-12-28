import PrecisionProgram

/-! Generating a uniform bit string of prescribed length. The postcondition
is indexed by integer codes, with a different continuation budget for each
code. This form permits rejection and reuse of the same generator. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace BitsDraw
open Pass Rare

def word : ℕ → ℕ → Bits → Bits
  | 0, _, x => x
  | k+1, i, x =>
    if i < 2^k then word k i (false::x) else word k (i-2^k) (true::x)

def state (y : Bits) (b : Bool) (k : ℕ) (x : Bits) : Store 3 :=
  four (marks k) y x [true] [] b
def flip : Atomic 3 := fun _ _ i => (![.pop,.keep,.push i,.keep],.wait)
def roll := loop (nonempty 0) (atom flip)
def price (z : Test) (k : ℕ) (v : ℕ → ℝ) :=
  2 * (2*(k:ℝ) + 1) * fee z + (∑ i ∈ range (2^k), v i) / (2:ℝ)^k
def half (v : ℕ → ℝ) (k : ℕ) (b : Bool) :=
  if b then (fun i => v (2^k+i)) else v

lemma cost_eq (z : Test) (k : ℕ) (v : ℕ → ℝ) :
    2*fee z + (2*fee z + (price z k (half v k true) + price z k (half v k false))/2)
      = price z (k+1) v := by
  simp only [price,half,if_true,Bool.false_eq_true,if_false,pow_succ,
    Nat.mul_two,sum_range_add,Nat.cast_succ]
  field_simp
  ring

lemma price_nn {v : ℕ → ℝ} (z : Test) (k : ℕ) (h : ∀ i, i < 2^k → 0 ≤ v i) :
    0 ≤ price z k v :=
  add_nonneg (mul_nonneg (by positivity) (fee_nonneg z))
    (div_nonneg (sum_nonneg fun i hi => h i (mem_range.mp hi)) (by positivity))

def accept (B : Entry 3) (y : Bits) (b : Bool) (k : ℕ) (x : Bits) (v : ℕ → ℝ) :=
  ∀ i, i < 2^k → 0 ≤ v i ∧ B (state y b 0 (word k i x)) (v i)

variable {O : Oracle} {z : Test} {y x : Bits} {b : Bool} {B : Entry 3} {v : ℕ → ℝ} {k : ℕ}

lemma split_accept (h : accept B y b (k+1) x v) (r : Bool) :
    accept B y b k (r::x) (half v k r) := by
  intro i hi
  cases r
  · have g := h i (by rw [pow_succ]; omega)
    rw [word,if_pos hi] at g
    exact g
  · have g := h (2^k+i) (by rw [pow_succ]; omega)
    rw [word,if_neg (by omega),Nat.add_sub_cancel_left] at g
    exact g

lemma tick (O : Oracle) (y : Bits) (b : Bool) (k : ℕ) (x : Bits) (r : Bool) :
    let a := state y b (k+1) x
    let u := flip (view a) a.reply r
    update O a u.1 u.2 = state y b k (r::x) := by
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

theorem roll_rule (h : accept B y b k x v) :
    Flow roll O z (point (state y b k x) (price z k v)) B := by
  let bodyCost (j : ℕ) (u : ℕ → ℝ) :=
    2*fee z + (price z j (half u j true) + price z j (half u j false))/2
  let J : Entry 3 := fun a c => ∃ j w u, a = state y b j w ∧
    c = price z j u ∧ accept B y b j w u
  let T : Entry 3 := fun a c => ∃ j w u, a = state y b (j+1) w ∧
    c = bodyCost j u ∧ accept B y b (j+1) w u
  have body : Flow (atom flip) O z T J := by
    apply atom_rule
    rintro _ _ ⟨j,w,u,rfl,rfl,hu⟩
    have hu' (r : Bool) : 0 ≤ price z j (half u j r) :=
      price_nn z j (fun i hi => (split_accept hu r i hi).1)
    have ht := hu' true
    have hf := hu' false
    have hn := fee_nonneg z
    refine ⟨by unfold bodyCost; positivity,fun r => price z j (half u j r),?_,le_rfl⟩
    exact fun r => ⟨j,r::w,half u j r,tick O y b j w r,rfl,split_accept hu r⟩
  have main : Flow roll O z J B := by
    apply loop_rule body
    rintro _ _ ⟨j,w,u,rfl,rfl,hu⟩
    refine ⟨price_nn z j (fun i hi => (hu i hi).1),?_⟩
    cases j with
    | zero =>
      refine ⟨fun _ => u 0,fun _ => (hu 0 (by decide)).2,?_⟩
      simp [price]
    | succ j =>
      refine ⟨fun _ => bodyCost j u,fun _ => ?_,?_⟩
      · exact ⟨j,w,u,rfl,rfl,hu⟩
      · unfold bodyCost
        linarith only [cost_eq z j u]
  exact main.atPoint ⟨k,x,v,rfl,rfl,h⟩

end BitsDraw
end
end BasisSampling.Program
