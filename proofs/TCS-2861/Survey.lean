import ChosenFrame

/-! A sequence of affine tests followed by a continuation.
The tree witnesses the depth and the probability law. Evaluating a
prefix needs only an array of answers and a single continuation. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open Compute Finset
variable {n b : ℕ} {ι α : Type} [DecidableEq ι]

def survey (v : ι → Row n) (F : (ι → Bool) → Plan n α) :
    List ι → (ι → Bool) → Plan n α
  | [], s => F s
  | j::l, s => .ask (v j) (survey v F l (Function.update s j true))
      (survey v F l (Function.update s j false))

def readTests (v : ι → Row n) (i : Grid n b) :
    List ι → (ι → Bool) → Option (ι → Bool)
  | [], s => some s
  | j::l, s => (test (v j) i).bind fun a => readTests v i l (Function.update s j a)

lemma survey_probe (v : ι → Row n) (F : (ι → Bool) → Plan n α)
    (l : List ι) (s : ι → Bool) (i : Grid n b) :
    (survey v F l s).probe i = (readTests v i l s).bind fun a => (F a).probe i := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [survey,probe,readTests]
    cases test (v j) i with
    | none => rfl
    | some a => cases a <;> exact ih _

lemma survey_depth (v : ι → Row n) (F : (ι → Bool) → Plan n α)
    {k : ℕ} (h : ∀ a, (F a).depth ≤ k) (l : List ι) (s : ι → Bool) :
    (survey v F l s).depth ≤ k+l.length := by
  induction l generalizing s with
  | nil => exact h s
  | cons j l ih =>
    rw [survey,depth,List.length_cons,←add_assoc]
    exact Nat.add_le_add_right (max_le (ih _) (ih _)) _

noncomputable def signs (v : ι → Row n) (x : Vec n) (j : ι) : Bool :=
  decide (0 ≤ (v j).val x)

lemma survey_answer (v : ι → Row n) (F : (ι → Bool) → Plan n α)
    (l : List ι) (s : ι → Bool) (x : Vec n) (hs : ∀ j, j ∉ l → s j = signs v x j) :
    (survey v F l s).answer x = (F (signs v x)).answer x := by
  induction l generalizing s with
  | nil =>
    have he : s = signs v x := funext (fun j => hs j (by simp))
    rw [survey,he]
  | cons j l ih =>
    have hh : ∀ k, k ∉ l → Function.update s j (signs v x j) k = signs v x k := by
      intro k hk
      by_cases he : k = j
      · simp [he]
      · simp [he,hs k (by simp [he,hk])]
    have hu := ih _ hh
    rw [survey,answer]
    split
    · rename_i ha
      simpa only [signs,decide_eq_true ha] using hu
    · rename_i ha
      simpa only [signs,decide_eq_false ha] using hu

end BasisSampling.Geometry.Exact.Binary.Plan
