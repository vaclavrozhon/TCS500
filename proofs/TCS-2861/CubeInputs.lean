import TileVolume

/-! Encoding a positive proposal by two inequalities per coordinate.
The proposal has center twice the radius. Thus each increment must
belong to the interval from one to three radii. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}
variable {ι : Type} [Fintype ι]

def width (m : ℕ) : ℚ := 1/(8*(m:ℚ)^2)

lemma width_eq (m : ℕ) : (width m:ℝ) = radius m := by simp [width,radius]
lemma width_size (m : ℕ) : Fits (8+2*m) (width m) := by
  have h : Fits 8 8 := by simpa using Fits.nat 8
  rw [width,pow_two]
  exact ((Fits.one 0).div (h.mul ((Fits.nat m).mul (Fits.nat m)))).mono (by omega)

def diffRow (a b : Fin n) : Row n := (Row.project b).minus (Row.project a)
def loRow (m : ℕ) (a b : Fin n) := (diffRow a b).minus (Row.scalar (width m))
def hiRow (m : ℕ) (a b : Fin n) := (Row.scalar (3*width m)).minus (diffRow a b)
def proposalData (m : ℕ) (L R : ι → Fin n) : RegionData n :=
  (Finset.univ.image fun i => loRow m (L i) (R i)) ∪
  (Finset.univ.image fun i => hiRow m (L i) (R i))

lemma proposal_exact (m : ℕ) (L R : ι → Fin n) (x : Vec n) :
    x ∈ feasible (proposalData m L R) ↔
      x ∘ R ∈ cube (center ι m) (radius m) (x ∘ L) := by
  have h₁ (i : ι) : 0 ≤ (loRow m (L i) (R i)).val x ↔
      x (L i) + center ι m i - radius m ≤ x (R i) := by
    simp only [loRow,diffRow,Row.val_minus,Row.val_project,Row.val_scalar,width_eq,center]
    constructor <;> intro hx <;> linarith
  have h₂ (i : ι) : 0 ≤ (hiRow m (L i) (R i)).val x ↔
      x (R i) ≤ x (L i) + center ι m i + radius m := by
    simp only [hiRow,diffRow,Row.val_minus,Row.val_project,Row.val_scalar,width_eq,
      Rat.cast_mul,Rat.cast_ofNat,center]
    constructor <;> intro hx <;> linarith
  simp only [feasible,Set.mem_ofPred_eq,proposalData,Finset.forall_mem_union,
    Finset.forall_mem_image,Finset.mem_univ,forall_const,h₁,h₂]
  rfl

lemma proposal_count (m : ℕ) (L R : ι → Fin n) :
    (proposalData m L R).card ≤ Fintype.card ι + Fintype.card ι :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ)
      (Finset.card_image_le.trans_eq Finset.card_univ))

lemma proposal_size (m : ℕ) (L R : ι → Fin n) : RowsAt (13+2*m) (proposalData m L R) := by
  have h (i : ι) : (diffRow (L i) (R i)).Bounded 1 :=
    (Row.project_bits _).minus (Row.project_bits _)
  intro u hu
  rcases Finset.mem_union.mp hu with hl|hr
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact ((h i).minus (.scalar (width_size m))).mono (by omega)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    have hc : Fits 3 3 := by simpa using Fits.nat 3
    exact ((Row.Bounded.scalar (hc.mul (width_size m))).minus (h i)).mono (by omega)
end Compute
end BasisSampling.Geometry.Exact
