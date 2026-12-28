import RationalRegion

/-! Splitting off the first coordinate in each affine inequality.
For fixed remaining coordinates every nonempty fiber is an interval.
Bounds constant along a fiber only decide whether it can be nonempty. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}
variable {n : ℕ}

abbrev Vec (n : ℕ) := Space (Fin n)
def put (t : ℝ) (y : Vec n) : Vec (n+1) :=
  Fin.cons (α:=fun _ => ℝ) t y

@[simp] lemma put_zero (t : ℝ) (y : Vec n) : put t y 0 = t := by simp [put]
@[simp] lemma put_succ (t : ℝ) (y : Vec n) (i : Fin n) : put t y i.succ = y i := by simp [put]

def slice (P : Set (Vec (n+1))) (y : Vec n) := {t | put t y ∈ P}
def onGraph (P : Set (Vec (n+1))) (f : Form (Fin n)) := {y | put (f y) y ∈ P}

lemma graph_region {P : Set (Vec (n+1))} (hp : Region P) {f : Form (Fin n)} (hf : Aff f) :
    Region (onGraph P f) := by
  refine hp.preimage (fun y => put (f y) y) ?_
  intro i
  cases i using Fin.cases with
  | zero => simp only [put_zero]; exact hf
  | succ i => simp only [put_succ]; exact .proj i

lemma graph_compact {P : Set (Vec (n+1))} (hp : IsCompact P) {f : Form (Fin n)} (hf : Aff f) :
    IsCompact (onGraph P f) := by
  have hc : Continuous (fun y => put (f y) y) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [put_zero]; exact hf.cont
    | succ i => simp only [put_succ]; exact continuous_apply _
  let drop : Vec (n+1) → Vec n := fun x j => x j.succ
  refine (hp.image (show Continuous drop from continuous_pi fun i => continuous_apply i.succ)).of_isClosed_subset
    (hp.isClosed.preimage hc) ?_
  intro y hy
  exact ⟨_,hy,by funext i; exact put_succ (f y) y i⟩

lemma Aff.split {f : Form (Fin (n+1))} (hf : Aff f) :
    ∃ (a : ℝ) (g : Form (Fin n)), RatVal a ∧ Aff g ∧ ∀ t y, f (put t y) = a*t + g y := by
  induction hf with
  | @const c hc => exact ⟨0,fun _ => c,.zero,.const hc,by simp⟩
  | proj i =>
    cases i using Fin.cases with
    | zero => exact ⟨1,fun _ => 0,.one,.const .zero,by simp⟩
    | succ i => exact ⟨0,fun y => y i,.zero,.proj i,by simp⟩
  | add _ _ h k =>
    obtain ⟨a,g,ha,hg,he⟩ := h
    obtain ⟨b,v,hb,hv,he'⟩ := k
    exact ⟨a+b,fun y => g y+v y,ha.add hb,hg.add hv,by intros; simp only [he,he']; ring⟩
  | @mul c _ hc _ h =>
    obtain ⟨a,g,ha,hg,he⟩ := h
    exact ⟨c*a,fun y => c*g y,hc.mul ha,.mul hc hg,by intros; simp only [he]; ring⟩

def Bounds (L R : Finset (Form (Fin n))) (y : Vec n) (t : ℝ) :=
  (∀ f ∈ L, f y ≤ t) ∧ (∀ f ∈ R, t ≤ f y)

lemma restrict_one {f : Form (Fin (n+1))} (hf : Aff f) :
    ∃ L R : Finset (Form (Fin n)), (∀ g ∈ L, Aff g) ∧ (∀ g ∈ R, Aff g) ∧
      ∀ y u, 0 ≤ f (put u y) → ∀ t, 0 ≤ f (put t y) ↔ Bounds L R y t := by
  obtain ⟨a,g,ha,hg,he⟩ := hf.split
  let v : Form (Fin n) := fun y => (-a⁻¹)*g y
  have hv : Aff v := .mul ha.inv.neg hg
  have eq (y : Vec n) : a ≠ 0 → a*v y = -g y := by
    intro h
    simp [v,h]
  rcases lt_trichotomy a 0 with h|h|h
  · refine ⟨∅,{v},by simp,by simpa using hv,fun y _ _ t => ?_⟩
    simp [he,Bounds]
    constructor
    · intro H
      by_contra! h'
      nlinarith [eq y h.ne,mul_lt_mul_of_neg_left h' h]
    · intro H
      nlinarith [eq y h.ne,mul_le_mul_of_nonpos_left H h.le]
  · exact ⟨∅,∅,by simp,by simp,by simp [he,h,Bounds]⟩
  · refine ⟨{v},∅,by simpa using hv,by simp,fun y _ _ t => ?_⟩
    simp [he,Bounds]
    constructor
    · intro H
      by_contra! h'
      nlinarith [eq y h.ne',mul_lt_mul_of_pos_left h' h]
    · intro H
      nlinarith [eq y h.ne',mul_le_mul_of_nonneg_left H h.le]

end Exact
end
end BasisSampling.Geometry
