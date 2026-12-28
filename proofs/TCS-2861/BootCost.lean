import SpareDigits

/-! A polynomial clock for a walk with unused random coordinates.
The deterministic initialization cost is now the cost of the
actual program. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def Holds (k : ℕ) := ∀ L, work L ≤ capacity k L

def allowance (k a b c L : ℕ) :=
  2*bootTime k L + 2 + (a+1)*((L+(work L+2*capacity k L)+1)^(b+1+1)*c)

lemma allowance_poly (k a b c : ℕ) : Bounded (allowance k a b c) := by
  have h := (Bounded.arg.add (work_bound.add ((Bounded.const 2).mul (cap_bounded k)))).add (.const 1)
  exact (((Bounded.const 2).mul (boot_poly k)).add (.const 2)).add
    ((Bounded.const (a+1)).mul ((h.pow (b+1+1)).mul (.const c)))

variable {k m L : ℕ} {α : Type}

lemma room (hk : Holds k) {t : Plan m α} (ht : t.threshold ≤ work L) :
    m ≤ capacity k L := by
  have h := ht.trans (hk L)
  unfold threshold at h
  omega

lemma reserved_cost (k a b : ℕ) : ∃ A B, ∀ {m : ℕ} {α : Type}
    (t : Plan m α) (L : ℕ) (h : m ≤ capacity k L), t.threshold ≤ work L →
      priceTree (t.reserve h) L (b+1) (bootTime k L) ((a:ℝ)+1) ≤ (poly A B L : ℝ) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (priceFactor (b+1))
  obtain ⟨A,B,h⟩ := (allowance_poly k a b c).majorant
  refine ⟨A,B,fun t L hr ht => le_trans ?_ (Nat.cast_le.mpr (h L))⟩
  have hn := factor_nn (b+1)
  have he : (t.reserve hr).threshold ≤ work L + 2*capacity k L :=
    Nat.add_le_add_right ((reserve_depth t hr).trans ((Nat.le_add_right _ _).trans ht)) _
  unfold priceTree allowance
  push_cast
  gcongr
  exact_mod_cast he

lemma bare {t : Plan m α} (ht : t.probe (Plan.start m) = none)
    {n : ℕ} (h : m ≤ n) : (t.reserve h).probe (Plan.start n) = none := by
  rw [reserve_probe]
  exact ht
end Stream
end
end BasisSampling.Program
