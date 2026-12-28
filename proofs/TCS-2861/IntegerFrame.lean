import DetBits

/-! Scale each candidate column by the integer slack of its
defining prefix. Each entry then equals the common denominator
times a signed incidence difference, irrespective of how small the
positive slack was. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Program.Minimize
noncomputable section
open Polar Geometry.Ellipsoid
open scoped Matrix
variable {n : ℕ} {f : Subsets n → ℤ}
variable {I : Subsets n → Prop} {p : Fin n → ℚ} {O : Subsets n → Bool}
variable {r : Order n}
open scoped Classical

abbrev ZMat (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  Matrix (Axis I p r) (Axis I p r) ℤ

def detZ (Z : ZMat I p r) : ℤ :=
  Determinant.enumerated ((free I p r).orderIsoOfFin rfl).toEquiv Z

lemma detZ_eq (Z : ZMat I p r) : detZ Z = Z.det :=
  Determinant.enumerated_eq _ _

def factorAt (O : Subsets n → Bool) (c : Choice I p r) (j : Axis I p r) : ℤ :=
  slackZ O p (pre (c j).1.val (c j).2.val)

def factors (O : Subsets n → Bool) (c : Choice I p r) :=
  ∏ j, (factorAt O c j : ℝ)

def intFrame (τ : Admissible I p r) (c : Choice I p r) : ZMat I p r :=
  Matrix.of fun i j => (Program.denom p:ℤ) * intTransform τ (c j).1 i (c j).2

def bitAt (σ : Order n) (S : Subsets n) (k : ℕ) : ℤ :=
  if h : k < n then (if σ.symm ⟨k,h⟩ ∈ S then 1 else 0) else 0

def rayZ (τ : Admissible I p r) (S : Subsets n) (j : Axis I p r) :=
  bitAt τ.val S (j.val-1) - bitAt τ.val S j.val

lemma rayZ_eq (τ : Admissible I p r) (S : Subsets n) (j : Axis I p r) :
    (rayZ τ S j:ℝ) = ray τ S j := by
  simp [rayZ,bitAt,ray,gaps,diff,Polar.pos,Polar.mark,apply_dite Int.cast,apply_ite Int.cast]

lemma factor_pos (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (c : Choice I p r) (j : Axis I p r) :
    (0:ℝ) < factorAt O c j := by
  rw [factorAt,slackZ_eq hm ho]
  exact mul_pos (by exact_mod_cast denom_pos p) (slack_pos hm hp hr _ _)

lemma factors_pos (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (c : Choice I p r) : 0 < factors O c :=
  Finset.prod_pos fun i _ => factor_pos hm ho hp hr c i

lemma intFrame_eq (hm : matroid I) (ho : Agrees O I) (hp : Promised I p)
    (hr : MaxChain I p r) (τ : Admissible I p r) (c : Choice I p r) (i j : Axis I p r) :
    (intFrame τ c i j:ℝ) = frame τ c i j * (factorAt O c j:ℝ) := by
  have he : (intTransform τ (c j).1 i (c j).2:ℝ) = transform τ (c j).1 i (c j).2 := by
    rw [←int_map]; rfl
  change (((Program.denom p:ℤ) * intTransform τ (c j).1 i (c j).2:ℤ):ℝ) =
    cellMap (c j).1 τ i (c j).2 * _
  rw [Int.cast_mul,Int.cast_natCast,he,cellMap,Matrix.mul_diagonal,length,
    factorAt,slackZ_eq hm ho]
  have h := (slack_pos hm hp hr (c j).1 (c j).2).ne'
  field_simp

lemma det_scaled (O : Subsets n → Bool) (c : Choice I p r) (V : Square I p r)
    (Z : ZMat I p r) (h : ∀ i j, (Z i j:ℝ) = V i j * (factorAt O c j:ℝ)) :
    (Z.det:ℝ) = V.det * factors O c := by
  have he : (Int.castRingHom ℝ).mapMatrix Z =
      V * Matrix.diagonal (fun j => (factorAt O c j:ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact h i j
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det,he,Matrix.det_mul,Matrix.det_diagonal]
  rfl

end
end BasisSampling.Program.Minimize
