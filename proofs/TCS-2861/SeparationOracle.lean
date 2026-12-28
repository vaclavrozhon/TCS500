import EllipsoidBox

/-! A quantitative stopping criterion for an integer separating
oracle. If every unsuccessful query strictly separates the center
from one fixed box of side 2^(-B), some query must succeed. -/
namespace BasisSampling.Geometry.Ellipsoid
noncomputable section
open MeasureTheory
open scoped Matrix
variable {n : ℕ} {t : ℝ} {v z : Fin n → ℝ}
open Walk

lemma too_small (hn : 0 < n) (B : ℕ) :
    (n:ℝ)^n * ratio n ^ rounds n B * 2^n < dyad B ^ n := by
  let k := (B+n+1)*n
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have he := converge hn (k+1)
  have h : (0:ℝ) < 2^k := by positivity
  calc
    _ ≤ ((2:ℝ)^n)^n * (1/2^(k+1)) * 2^n := by
      unfold rounds
      have hq := ratio_nn hn
      gcongr
    _ = dyad B ^ n / 2 := by
      rw [show k = (B+n+1)*n from rfl,Nat.add_mul,Nat.add_mul,Nat.one_mul,
        pow_succ,pow_add,pow_add,dyad,div_pow,one_pow,pow_mul,pow_mul]
      field_simp
    _ < _ := half_lt_self (pow_pos (dyad_pos _) _)

def run (oracle : Frame n → Fin n → ℤ) : ℕ → Frame n
  | 0 => Frame.start n
  | k+1 => let E := run oracle k; E.next (oracle E)

lemma run_positive (hn : 0 < n) (oracle : Frame n → Fin n → ℤ) (k : ℕ) :
    0 < (run oracle k).d := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (factor_pos hn)

theorem stop (hn : 0 < n) (oracle : Frame n → Fin n → ℤ) (good : Frame n → Prop)
    (u : Fin n → ℝ) (B : ℕ) (hu : block u (dyad B) ⊆ Set.Icc (0 : Fin n → ℝ) 1)
    (hcut : ∀ E, 0 < E.d → ¬good E → ∀ x ∈ block u (dyad B),
      vector (oracle E) ⬝ᵥ x < vector (oracle E) ⬝ᵥ E.center) :
    ∃ k < rounds n B, good (run oracle k) := by
  by_contra! h
  have hm (k : ℕ) (hk : k ≤ rounds n B) :
      block u (dyad B) ⊆ (run oracle k).region ∧
      0 < (run oracle k).basis.det ∧
      (run oracle k).basis.det ≤ (n:ℝ)^n * ratio n^k := by
    induction k with
    | zero =>
      rw [run,Frame.start_det,pow_zero,mul_one]
      exact ⟨fun _ hx => Frame.start_covers hn (hu hx),by positivity,le_rfl⟩
    | succ k ih =>
      obtain ⟨hs,hp,hb⟩ := ih (by omega)
      have hh := hcut _ (run_positive hn oracle k) (h k hk)
      have hy : u ∈ block u (dyad B) :=
        ⟨le_rfl,fun _ => le_add_of_nonneg_right (dyad_pos B).le⟩
      have hw := (Frame.keep hn (hs hy) (hh _ hy)).2
      obtain ⟨hp',hh'⟩ := Frame.smaller hn hp hw
      refine ⟨fun x hx => (Frame.keep hn (hs hx) (hh _ hx)).1,hp',hh'.trans ?_⟩
      rw [pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (ratio_nn hn)
  obtain ⟨hu',hp,hb⟩ := hm _ le_rfl
  have hh := volume_bound (dyad_pos B).le hu' hp.le
  exact (too_small hn B).not_ge (hh.trans (mul_le_mul_of_nonneg_right hb (by positivity)))

end
end BasisSampling.Geometry.Ellipsoid
