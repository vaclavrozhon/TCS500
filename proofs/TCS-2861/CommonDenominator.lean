import RankProgram

/-! The common denominator is computed by a loop of products.
All partial products are bounded by the full denominator. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize

def partialDen (s : Instance) (j : ℕ) :=
  ∏ t : Fin s.n, if t.val < j then (s.p t).den else 1

lemma den_step (s : Instance) (j : ℕ) (hj : j < s.n) :
    partialDen s (j+1) = partialDen s j * (s.p ⟨j,hj⟩).den := by
  let k : Fin s.n := ⟨j,hj⟩
  have he (t : Fin s.n) : (if t.val < j+1 then (s.p t).den else 1) =
      (if t.val < j then (s.p t).den else 1) * (if t = k then (s.p t).den else 1) := by
    by_cases h : t = k
    · subst t; simp [k]
    have hn : t.val ≠ j := fun ht => h (Fin.ext ht)
    simp [h,show (t.val < j+1) = (t.val < j) by exact propext (by omega)]
  simp only [partialDen,he,prod_mul_distrib]
  simp [k]

lemma den_bound (s : Instance) (j : ℕ) : partialDen s j ≤ denom s.p := by
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro t _
  split
  · exact le_rfl
  · exact (s.p t).den_pos

variable {s : ι → Instance}

lemma Computes.dim (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Unary O L x (fun i => (s i).n) := by
  have hh : Computes O L x (fun i => (s i).input ++ []) :=
    h.congr (fun _ => (List.append_nil _).symm)
  exact (hh.ground hx).1

lemma Computes.common (h : Computes O L x (fun i => (s i).input)) (hx : Sized L x) :
    Natural O L x (fun i => denom (s i).p) := by
  have hs : Small L (fun i => denom (s i).p) :=
    (Small.twoPow h.size).below (fun i => denom_le _)
  have he : Natural O L x (fun i => partialDen (s i) (s i).n) := by
    apply (h.dim hx).forValue hx (fun i => partialDen (s i)) _ hs (fun i j _ => den_bound _ _)
    · intro κ p j hj w hw hi hc hp
      let k := fun t => (⟨j t,hj t⟩ : Fin (s (p t)).n)
      have hd := ((hi.seq (h.reindex p)).entry hw k hc).2
      exact (hp.times hd hw).congr (fun i => (den_step _ _ (hj i)).symm)
    · apply (Natural.const O hx 1).congr
      intro i; simp [partialDen]
  exact he.congr (fun i => by simp [partialDen,denom])

lemma Computes.scaledEntry (h : Computes O L x (fun i => (s i).input))
    (hx : Sized L x) (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => scaled (s i).p (j i)) := by
  have he := h.entry hx j hj
  exact (((h.common hx).div he.2 hx).cast hx).mul he.1 hx

end
end BasisSampling.Program.Tape
