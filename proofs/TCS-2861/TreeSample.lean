import GridRefresh

/-! Exact execution of a finite affine decision tree from fair bits.
The initialization and the response to each new digit vector are
deterministic. The loop controller, the random choices and the
unbounded running-time estimate are proved here. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical
variable {n k : ℕ} {α Q R : Type} {z : Test} {O : Oracle} {P : Block 3 Q} {U : Block 3 R}
variable [Fintype α] {m d : ℕ} {a : ℝ} {t : Plan n α} {L : Layout n}
    {out : α → Store 3 → Prop} {g : α → ℝ} {C : Entry 3}

lemma repeat_grid (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w u, out w u → C u (g w))
    (h : Refinement P O t L out m d a) :
    Flow (reject P) O z (waitTest t L z m d a g C) C := by
  apply loop_rule (refresh ha hg hc h)
  rintro _ _ (⟨v,⟨k,i,hi,rfl,rfl⟩,rfl⟩|⟨hm,u,hu,hu',rfl⟩)
  · have hn := fee_nonneg z
    have hh := balance_nn (t:=t) (m:=m) (d:=d) (z:=z) ha hg i
    refine ⟨by positivity,fun _ => t.account m d (a*fee z) g k i,?_,by linarith⟩
    exact fun _ => ⟨k,i,hi,rfl,rfl⟩
  · have hn := fee_nonneg z
    refine ⟨by positivity,fun _ => u,?_,by linarith⟩
    intro b
    simpa [nonempty,view,hm] using hu

def priceTree (t : Plan n α) (m d s : ℕ) (a : ℝ) :=
  2*(s:ℝ) + 2 + a*(((m+t.threshold+1:ℕ):ℝ)^(d+1)*priceFactor d)

theorem sample_tree {u v : Store 3} {s : ℕ} (ha : 0 ≤ a) (hg : ∀ w, 0 ≤ g w)
    (hc : ∀ w y, out w y → C y (g w))
    (hu : Exec U O u v s) (hv : Ended t L out 0 (start n) v)
    (h : Refinement P O t L out m d a) :
    Flow (sample U P) O z
      (point u (priceTree t m d s a * fee z + ∑ w, t.chance w * g w)) C := by
  obtain ⟨c,hc',hn,hb⟩ := close_prefix (m:=m) (d:=d) (z:=z) ha hg hc hv
  have he := hu.post (z:=z) (B:=waitTest t L z m d a g C) hn hc'
  apply (he.seq (repeat_grid ha hg hc h)).increase
  have hp := mul_le_mul_of_nonneg_left (t.future_initial m d) (mul_nonneg ha (fee_nonneg z))
  rw [Plan.account,t.payoff_start] at hb
  unfold priceTree
  linarith only [hb,hp]

end Stream
end
end BasisSampling.Program
