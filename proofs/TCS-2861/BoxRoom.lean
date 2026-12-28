import BalancedCuts

/-! A local version of the volume inequality. The target set has a
small margin near weighted sums, only inside their coordinate box.
This condition is inherited by both children after a parallel cut. -/
namespace BasisSampling.Geometry
noncomputable section
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι : Type} [Fintype ι]
variable {a b δ : ℝ} {A B C : Set (Space ι)}

def blend (a b : ℝ) (x y : Space ι) : Space ι := fun i => a*x i + b*y i
def spread (A : Set (Space ι)) (δ : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ i, x i - y i ≤ δ

def Room (a b δ : ℝ) (A B C : Set (Space ι)) :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z, dist z (blend a b x y) ≤ δ →
    (∀ i, ∃ u ∈ A, ∃ v ∈ B, blend a b u v i ≤ z i) →
    (∀ i, ∃ u ∈ A, ∃ v ∈ B, z i ≤ blend a b u v i) → z ∈ C

lemma Room.swap (h : Room a b δ A B C) : Room b a δ B A C := by
  have he (x y : Space ι) : blend b a y x = blend a b x y := by
    funext i
    exact add_comm _ _
  intro y hy x hx z hz hl hu
  rw [he] at hz
  apply h x hx y hy z hz
  · intro i
    obtain ⟨v,hv,u,hu,h⟩ := hl i
    rw [he] at h
    exact ⟨u,hu,v,hv,h⟩
  · intro i
    obtain ⟨v,hv,u,hu,h⟩ := hu i
    rw [he] at h
    exact ⟨u,hu,v,hv,h⟩

lemma Room.lower (h : Room a b δ A B C) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) (s t : ℝ) :
    Room a b δ (lower A i s) (lower B i t) (lower C i (a*s+b*t)) := by
  intro x hx y hy z hz hl hu
  constructor
  · apply h x hx.1 y hy.1 z hz
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hl k
      exact ⟨u,hu.1,v,hv.1,he⟩
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hu k
      exact ⟨u,hu.1,v,hv.1,he⟩
  · obtain ⟨u,hu,v,hv,he⟩ := hu i
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
      (mul_le_mul_of_nonneg_left hv.2 hb))

lemma Room.upper (h : Room a b δ A B C) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) (s t : ℝ) :
    Room a b δ (upper A i s) (upper B i t) (upper C i (a*s+b*t)) := by
  intro x hx y hy z hz hl hu
  constructor
  · apply h x hx.1 y hy.1 z hz
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hl k
      exact ⟨u,hu.1,v,hv.1,he⟩
    · intro k
      obtain ⟨u,hu,v,hv,he⟩ := hu k
      exact ⟨u,hu.1,v,hv.1,he⟩
  · obtain ⟨u,hu,v,hv,he⟩ := hl i
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha)
      (mul_le_mul_of_nonneg_left hv.2 hb)) he

omit [Fintype ι] in
lemma bounds_box (h : IsCompact A) (hn : A.Nonempty) :
    ∃ l u : Space ι, l ≤ u ∧ A ⊆ Icc l u ∧
      (∀ i, ∃ x ∈ A, x i = l i) ∧ (∀ i, ∃ x ∈ A, x i = u i) := by
  choose L hL hmin using fun i : ι => h.exists_isMinOn hn (continuous_apply i).continuousOn
  choose U hU hmax using fun i : ι => h.exists_isMaxOn hn (continuous_apply i).continuousOn
  exact ⟨fun i => L i i,fun i => U i i,fun i => hmin i (hU i),
    fun _ hx => ⟨fun i => hmin i hx,fun i => hmax i hx⟩,
    fun i => ⟨_,hL i,rfl⟩,fun i => ⟨_,hU i,rfl⟩⟩

end
end BasisSampling.Geometry
