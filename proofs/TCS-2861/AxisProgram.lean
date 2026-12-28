import FreeCounts

/-! Conversion between the rank of a free prefix and its actual
length. This also fixes the tape order on the rows and columns. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}


lemma length_rank (A : Finset ℕ) (k : A) :
    (A.filter (· < k.val)).card = ((A.orderIsoOfFin rfl).symm k).val := by
  let e := A.orderIsoOfFin rfl
  have he : (Iio (e.symm k)).image (fun j => (e j).val) = A.filter (· < k.val) := by
    ext z
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨(e j).property,show e j < k from by
        simpa using e.strictMono (mem_Iio.mp hj)⟩
    · rintro ⟨hz,hk⟩
      exact ⟨e.symm ⟨z,hz⟩,mem_Iio.mpr (e.symm.strictMono (show (⟨z,hz⟩ : A) < k from hk)),
        by simp⟩
  have hinj : Function.Injective (fun j => (e j).val) :=
    fun _ _ ht => e.injective (Subtype.ext ht)
  rw [←he,card_image_of_injective _ hinj,Fin.card_Iio]

namespace Instance
def coordinate (s : Instance) (j : Fin s.dim) : Fin (s.n+1) :=
  ⟨(s.layout.symm j).val,mem_range.mp (mem_sdiff.mp (s.layout.symm j).property).1⟩

lemma eq_coordinate (s : Instance) (k : Fin (s.n+1)) (j : Fin s.dim) :
    k = s.coordinate j ↔ k.val ∈ s.active ∧ (s.active.filter (· < k.val)).card = j.val := by
  constructor
  · rintro rfl
    refine ⟨(s.layout.symm j).property,?_⟩
    have r := length_rank s.active (s.layout.symm j)
    exact r.trans (congrArg Fin.val (s.layout.apply_symm_apply j))
  · rintro ⟨h,hc⟩
    let a : s.AxisIndex := ⟨k.val,h⟩
    have he : s.layout a = j :=
      Fin.ext ((length_rank s.active a).symm.trans hc)
    rw [←he]
    apply Fin.ext
    simp [coordinate,a]
end Instance

lemma Computes.axisLength
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, Fin (s i).dim) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => ((s i).layout.symm (j i)).val) := by
  apply (h.dim hx).succ.locate hx (fun i => (s i).coordinate (j i))
  intro κ p k w hw hi hc
  have r := hi.seq (h.reindex p)
  have he := (r.freeCount hw hc).equal ((hj.reindex p).after hi) hw
  apply ((r.freeTest hw k hc).two he hw (· && ·)).cong
  intro i; simp [Instance.eq_coordinate]

lemma Computes.axisRank
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (j : ∀ i, (s i).AxisIndex) (hj : Unary (fun i => (s i).oracle) L x (fun i => (j i).val)) :
    Unary (fun i => (s i).oracle) L x (fun i => ((s i).layout (j i)).val) :=
  (h.freeCount hx hj).congr (fun i => length_rank (s i).active (j i))
end
end BasisSampling.Program.Tape
