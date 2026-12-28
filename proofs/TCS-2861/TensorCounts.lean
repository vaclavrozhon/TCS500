import TensorFlow

/-! The coordinate choice is rational. The new transition counts
use integer products and two equality tests. Reindexing the resulting
chain preserves its disagreement bound and transition counts. -/
open Atlas500.GroupC Finset
namespace BasisSampling.Walk
noncomputable section
namespace Tensor
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} {W : α → α → ℝ} {V : β → β → ℝ} {K L : ℕ}

def unionCount (A B K L : ℕ) (u : α → α → ℕ) (v : β → β → ℕ) (i j : α × β) : ℕ :=
  (if i.2 = j.2 then K*B*u i.1 j.1 else 0) +
  (if i.1 = j.1 then L*A*v i.2 j.2 else 0)

def unionDen (A B K L : ℕ) := (K+L)*A*B

lemma union_counts (h : Bound μ W K) (g : Bound ν V L)
    {A B : ℕ} {u : α → α → ℕ} {v : β → β → ℕ}
    (hu : ∀ i j, (u i j:ℝ) = A*(W i j / μ i))
    (hv : ∀ i j, (v i j:ℝ) = B*(V i j / ν i)) (i j : α × β) :
    (unionCount A B K L u v i j : ℝ) = unionDen A B K L *
      (sweep μ ν W V K L i j / joint μ ν i) := by
  have hp := h.pos i.1
  have hq := g.pos i.2
  have hk := h.positive
  have hl := g.positive
  have hs : (0:ℝ) < (K:ℝ)+L := by positivity
  unfold unionCount unionDen sweep left right joint
  split_ifs <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero,hu,hv] <;>
    field_simp <;> ring

lemma union_limit (m n : ℕ) (h : K ≤ 65536*m^3) (g : L ≤ 65536*n^3) :
    K+L ≤ 65536*(m+n)^3 := by
  nlinarith only [h,g,Nat.zero_le (m^2*n),Nat.zero_le (m*n^2)]

def rename (e : α ≃ β) (W : β → β → ℝ) (i j : α) := W (e i) (e j)

lemma renamed_tv (e : α ≃ β) (V : β → β → ℝ) (f : α → ℝ) :
    tv (rename e V) f = tv V (fun b => f (e.symm b)) := by
  unfold tv rename
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  refine Fintype.sum_equiv e _ _ ?_
  intro j
  simp

lemma relabel (e : α ≃ β) (he : ∀ i, μ i = ν (e i)) (h : Bound ν V K) :
    Bound μ (rename e V) K := by
  have hm : law μ := by
    refine ⟨fun i => (he i).symm ▸ h.prob.1 (e i),?_⟩
    exact (Fintype.sum_equiv e _ _ he).trans h.prob.2
  refine ⟨hm,fun i => by rw [he]; exact h.pos _,fun _ _ => h.nn _ _,
    fun _ _ => h.sym _ _,?_,h.positive,?_⟩
  · intro i
    rw [he,←h.row]
    exact Fintype.sum_equiv e _ _ (fun j => rfl)
  · intro f hf
    have hu : independent μ = rename e (independent ν) := by
      funext i j
      simp only [rename,independent,he]
    rw [hu,renamed_tv,renamed_tv]
    exact h.cross _ (fun b => hf _)

lemma gap_bound {n : ℕ} (p : Fin n → ℚ) (hk : K ≤ 65536 * n^3) (hpos : 0 < K) :
    (Program.inverseGap p : ℝ)⁻¹ ≤ (2*(K:ℝ))⁻¹ := by
  apply inv_anti₀ (by positivity)
  have h : 2*n ≤ Program.N p := by
    have he := Program.Rare.dimension_le p
    unfold Program.N
    omega
  have hh : 2*K ≤ Program.inverseGap p := by
    unfold Program.inverseGap
    nlinarith only [hk, Nat.pow_le_pow_left h 3,Nat.zero_le (n^3)]
  exact_mod_cast hh

end Tensor
end
end BasisSampling.Walk
