import RationalWalk

/-! Fix the reduced fractions in the transition matrix. Their
denominators determine the common multiple and the decoder table
without any arbitrary scaling. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

def RatVal.fraction {x : ℝ} (h : RatVal x) : ℚ := Classical.choose h
lemma RatVal.fraction_spec {x : ℝ} (h : RatVal x) : (h.fraction : ℝ) = x :=
  Classical.choose_spec h
lemma RatVal.fraction_unique {x : ℝ} (h : RatVal x) {q : ℚ} (hq : (q:ℝ) = x) : h.fraction = q := by
  exact_mod_cast h.fraction_spec.trans hq.symm

def denominator [Fintype ι] (f : ι → ℚ) := ∏ i, (f i).den
def numerator [Fintype ι] (f : ι → ℚ) (i : ι) :=
  (f i).num.toNat * (denominator f / (f i).den)

lemma denominator_pos [Fintype ι] (f : ι → ℚ) : 0 < denominator f :=
  Finset.prod_pos fun i _ => (f i).den_pos

theorem clear_entry [Fintype ι] (f : ι → ℚ) (i : ι) (h : (0:ℝ) ≤ f i) :
    (numerator f i : ℝ) = denominator f * (f i:ℝ) := by
  have hd : (f i).den ∣ denominator f := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have he : (((denominator f / (f i).den : ℕ) : ℝ) * (f i).den) = denominator f := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hp : (0:ℝ) < (f i).den := by exact_mod_cast (f i).den_pos
  rw [Rat.cast_def] at h
  have nn : (0:ℝ) ≤ (f i).num := by simpa using (le_div_iff₀ hp).mp h
  have hn : 0 ≤ (f i).num := by exact_mod_cast nn
  have ht : ((f i).num.toNat:ℝ) = (f i).num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [numerator,Nat.cast_mul,ht,Rat.cast_def,←he,mul_assoc,mul_div_cancel₀ _ hp.ne',mul_comm]

end Exact
end
end BasisSampling.Geometry

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry Geometry.Exact

def fractions (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (z : Admissible I p r × Admissible I p r) : ℚ :=
  ((rational_kernel hm hp hr τ c hn z.1 z.2).div (rational_stationary z.1)).fraction

lemma fraction_entry (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (i j : Admissible I p r) :
    (fractions hm hp hr τ c hn (i,j):ℝ) = kernel τ c i j / stationary I p r i :=
  RatVal.fraction_spec _

def counted (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) : BitsDraw.Chain I p r where
  W := kernel τ c
  φ := (inverseGap p:ℝ)⁻¹
  flow := flow hm hp hr τ c hn hs
  cut := le_rfl
  B := denominator (fractions hm hp hr τ c hn)
  positive := denominator_pos _
  w i j := numerator (fractions hm hp hr τ c hn) (i,j)
  counts i j := by
    have h := flow hm hp hr τ c hn hs
    have he := fraction_entry hm hp hr τ c hn i j
    rw [←he]
    exact clear_entry _ _ (he.symm ▸ div_nonneg (h.nn i j) (h.pos i).le)

end Polar
end
end BasisSampling.Program
