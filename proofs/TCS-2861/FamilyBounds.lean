import WordPrograms

/-! A class of polynomial bounds on a family of executions. Indexing
the bounds by inputs lets us work with promised inputs and changing
dimensions without encoding the promises on a tape. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def Short (L f : ι → ℕ) := ∃ a b : ℕ, ∀ i, f i ≤ a*(L i+1)^b

namespace Short

lemma const (L : ι → ℕ) (c : ℕ) : Short L (fun _ => c) :=
  ⟨c,0,by simp⟩
lemma arg (L : ι → ℕ) : Short L L :=
  ⟨1,1,by simp⟩
lemma reindex (h : Short L f) (e : κ → ι) :
    Short (fun i => L (e i)) (fun i => f (e i)) := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b,fun i => t (e i)⟩
lemma below (h : Short L f) (hg : ∀ i, g i ≤ f i) : Short L g := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b,fun i => (hg i).trans (t i)⟩
lemma add (h : Short L f) (k : Short L g) : Short L (fun i => f i + g i) := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨c,d,u⟩ := k
  refine ⟨a+c,b+d,fun i => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((t i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((u i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
lemma mul (h : Short L f) (k : Short L g) : Short L (fun i => f i * g i) := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨c,d,u⟩ := k
  refine ⟨a*c,b+d,fun i => (Nat.mul_le_mul (t i) (u i)).trans ?_⟩
  rw [pow_add]
  exact le_of_eq (by ring)
lemma pow (h : Short L f) (b : ℕ) : Short L (fun i => f i ^ b) := by
  obtain ⟨a,d,t⟩ := h
  refine ⟨a^b,d*b,fun i => ?_⟩
  rw [pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (t i) _
lemma trans (h : Short f g) (k : Short L f) : Short L g := by
  obtain ⟨a,b,t⟩ := h
  exact ((const L a).mul ((k.add (.const L 1)).pow b)).below t
lemma clock (h : Short L f) : ∃ a b, ∀ i, f i ≤ poly a b (L i) := by
  obtain ⟨a,b,t⟩ := h
  refine ⟨a,b,fun i => (t i).trans ?_⟩
  unfold poly
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

lemma rare (h : Short (fun i => 2^((L i+2)^2)) f) :
    ∃ k, ∀ i, Polar.Scale (L i+2) k (f i) := by
  obtain ⟨a,b,t⟩ := h
  refine ⟨a+(1+1)*b,fun i => ?_⟩
  have hh : 1 ≤ L i+2 := by omega
  have hp : Polar.Scale (L i+2) 1 (2^((L i+2)^2)) := Polar.Scale.expo (by simp)
  exact ((Polar.Scale.small hh a).mul ((hp.add hh Polar.Scale.one).pow b)).weaken (t i)

end Short
end
end BasisSampling.Program.Tape
