import MomentStep

/-! Expand a polynomial in powers of its first coordinate. A
coefficient is a polynomial on the remaining coordinates. This is
a finite calculation by addition and multiplication. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ

def powerTerm (k : ℕ) (g : Form (Fin n)) (x : Vec (n+1)) :=
  x 0 ^ k * g (tail x)

inductive Expanded : Form (Fin (n+1)) → Prop where
  | term (k : ℕ) {g : Form (Fin n)} (hg : Poly g) : Expanded (powerTerm k g)
  | add {f g : Form (Fin (n+1))} (hf : Expanded f) (hg : Expanded g) :
      Expanded (fun x => f x + g x)

variable {f g : Form (Fin (n+1))}
lemma Expanded.cont (h : Expanded f) : Continuous f := by
  induction h with
  | @term k g hg =>
    exact ((continuous_apply _).pow _).mul
      (hg.cont.comp (show Continuous (@tail n) from continuous_pi fun i => continuous_apply i.succ))
  | add _ _ h k => exact h.add k

lemma Expanded.mul_term (hf : Expanded f) (k : ℕ) {w : Form (Fin n)} (hw : Poly w) :
    Expanded (fun x => f x * powerTerm k w x) := by
  induction hf with
  | @term l u hu =>
    have he : (fun x => powerTerm l u x * powerTerm k w x) =
        powerTerm (l+k) (fun y => u y * w y) := by
      funext x
      simp only [powerTerm,pow_add]
      ring
    rw [he]
    exact .term _ (hu.mul hw)
  | add _ _ h k =>
    simp only [add_mul]
    exact .add h k

lemma Expanded.mul (hf : Expanded f) (hg : Expanded g) :
    Expanded (fun x => f x * g x) := by
  induction hg with
  | term k h => exact hf.mul_term k h
  | add _ _ h k =>
    simp only [mul_add]
    exact .add h k

lemma Poly.expand (h : Poly f) : Expanded f := by
  induction h with
  | @aff g hg =>
    obtain ⟨a,u,ha,hu,he⟩ := hg.split
    have hh : g = fun x => powerTerm 1 (fun _ => a) x + powerTerm 0 u x := by
      funext x
      have hx : put (x 0) (tail x) = x := by
        funext i
        cases i using Fin.cases with
        | zero => rw [put_zero]
        | succ j => rw [put_succ]; rfl
      have h := he (x 0) (tail x)
      rw [hx] at h
      simpa only [powerTerm,pow_zero,pow_one,one_mul,mul_comm a] using h
    rw [hh]
    exact .add (.term 1 (.aff (.const ha))) (.term 0 (.aff hu))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem dimension_step (ih : RationalMoments (Fin n)) : RationalMoments (Fin (n+1)) := by
  intro P hp hc f hf
  have he := hf.expand
  clear hf
  induction he with
  | @term k g hg =>
    have he (t : ℝ) (y : Vec n) : powerTerm k g (put t y) = t^k * g y := by
      have h : tail (put t y) = y := funext (fun i => put_succ _ _ _)
      rw [powerTerm,h,put_zero]
    rw [fubini_head hc (Expanded.term k hg).cont]
    simp_rw [he]
    exact moment_step ih hp hc hg k
  | add hf hg h k =>
    rw [integral_add (hf.cont.continuousOn.integrableOn_compact hc)
      (hg.cont.continuousOn.integrableOn_compact hc)]
    exact h.add k

theorem moments (n : ℕ) : RationalMoments (Fin n) := by
  induction n with
  | zero =>
    intro P _ _ f hf
    rcases P.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simpa [h] using RatVal.zero
    have hp : P = univ := eq_univ_of_forall (fun y => Subsingleton.elim x y ▸ hx)
    have he : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
    rw [hp,setIntegral_univ,he,integral_const]
    have hv : (volume : Measure (Vec 0)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = _
      simp
    rw [measureReal_def,hv,ENNReal.toReal_one,one_smul]
    exact hf.value (fun i => Fin.elim0 i)
  | succ n ih => exact dimension_step ih

end Exact
end
end BasisSampling.Geometry
