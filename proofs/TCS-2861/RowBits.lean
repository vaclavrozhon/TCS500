import ScalarBits

/-! A constraint produces at most one upper or lower height.
Substituting a height does not increase the number of constraints
and grows the coefficient size by at most a constant factor. -/
namespace BasisSampling.Geometry.Exact
namespace Compute
open MeasureTheory Set Filter Topology
variable {n : ℕ}

def Row.Bounded (b : ℕ) (u : Row n) := Fits b u.bias ∧ ∀ i, Fits b (u.coef i)
def RowsAt (b : ℕ) (p : RegionData n) := ∀ u ∈ p, u.Bounded b
def FactorsAt (b : ℕ) (a : Factors n) := ∀ u ∈ a, u.Bounded b

variable {b c : ℕ}

namespace Row.Bounded
lemma mono {u : Row n} (hu : u.Bounded b) (h : b ≤ c) : u.Bounded c :=
  ⟨hu.1.mono h,fun i => (hu.2 i).mono h⟩
lemma scalar {x : ℚ} (h : Fits b x) : (Row.scalar (n:=n) x).Bounded b :=
  ⟨h,fun _ => Fits.zero b⟩
lemma plus {u v : Row n} (hu : u.Bounded b) (hv : v.Bounded c) :
    (u.plus v).Bounded (b+c+1) := ⟨hu.1.add hv.1,fun i => (hu.2 i).add (hv.2 i)⟩
lemma times {u : Row n} (hu : u.Bounded b) {q : ℚ} (hq : Fits c q) :
    (u.times q).Bounded (c+b) := ⟨hq.mul hu.1,fun i => hq.mul (hu.2 i)⟩
lemma drop {u : Row (n+1)} (hu : u.Bounded b) : u.drop.Bounded b :=
  ⟨hu.1,fun i => hu.2 i.succ⟩
lemma root {u : Row (n+1)} (hu : u.Bounded b) : u.root.Bounded (2*b+1) :=
  (hu.drop.times (hu.2 0).inv.neg).mono (by omega)
lemma restrictTo {u : Row (n+1)} (hu : u.Bounded b) {h : Row n} (hh : h.Bounded (2*b+1)) :
    (Row.restrictTo h u).Bounded (4*b+2) :=
  (hu.drop.plus (hh.times (hu.2 0))).mono (by omega)
end Row.Bounded

variable {p : RegionData (n+1)}

lemma RowsAt.lower (hp : RowsAt b p) : RowsAt (2*b+1) (lower p) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact .scalar (Fits.two.neg.mono (by omega))
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (hp v (Finset.mem_filter.mp hv).1).root

lemma RowsAt.upper (hp : RowsAt b p) : RowsAt (2*b+1) (upper p) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact .scalar (Fits.two.mono (by omega))
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (hp v (Finset.mem_filter.mp hv).1).root

lemma RowsAt.face (hp : RowsAt b p) {h : Row n} (hh : h.Bounded (2*b+1)) :
    RowsAt (4*b+2) (face p h) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  exact (hp v hv).restrictTo hh

lemma FactorsAt.next {a : Factors n} (ha : FactorsAt b a) {h : Row n}
    (hh : h.Bounded (2*b+1)) (k : ℕ) : FactorsAt (4*b+2) (List.replicate k h ++ a) := by
  intro u hu
  rcases List.mem_append.mp hu with hl|hr
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    exact hh.mono (by omega)
  · exact (ha u hr).mono (by omega)

lemma upper_count (p : RegionData (n+1)) : (upper p).card ≤ p.card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)
lemma lower_count (p : RegionData (n+1)) : (lower p).card ≤ p.card+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)) _)

end Compute
end BasisSampling.Geometry.Exact
