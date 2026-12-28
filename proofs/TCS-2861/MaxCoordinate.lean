import DotProduct

/-! Computing the largest absolute coordinate and the integer
normalization used to round a separating direction. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Geometry.Ellipsoid

def firstMax {n : ℕ} (a : Fin n → ℤ) (j : ℕ) :=
  (univ.filter (fun t : Fin n => t.val < j)).sup (fun t => (a t).natAbs)

lemma max_step {n : ℕ} (a : Fin n → ℤ) (j : ℕ) (hj : j < n) :
    firstMax a (j+1) = max (a ⟨j,hj⟩).natAbs (firstMax a j) := by
  let k := (⟨j,hj⟩ : Fin n)
  have he : (univ.filter (fun t : Fin n => t.val < j+1)) =
      insert k (univ.filter (fun t : Fin n => t.val < j)) := by
    ext t
    simp [k,Fin.ext_iff]
    omega
  unfold firstMax
  rw [he,sup_insert]

variable {a : ∀ i, Fin (f i) → ℤ}

lemma Vec.peak (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Natural O L x (fun i => height (a i)) := by
  obtain ⟨B,hB,hu⟩ := Table.intBound (a:=a) h
  have he : Natural O L x (fun i => firstMax (a i) (f i)) := by
    apply hn.forValue hx (fun i => firstMax (a i)) _ (Small.twoPow hB)
    · intro i j _
      exact Finset.sup_le (fun k _ => hu i k)
    · intro κ p j hj w hw hi hc hs
      let k := fun t => (⟨j t,hj t⟩ : Fin (f (p t)))
      have hv := ((h.pull p hi).get hw k hc).2
      apply ((hv.less hs hw).pickNat hw hs hv).congr
      intro i
      rw [max_step _ _ (hj i)]
      simp only [decide_eq_true_eq,k]
      split
      · exact (max_eq_right (by omega)).symm
      · exact (max_eq_left (by omega)).symm
    · apply (Natural.const O hx 0).congr
      intro i; simp [firstMax]
  exact he.congr (fun i => by simp [firstMax,height])

lemma Unary.prec (hn : Unary O L x f) (hx : Sized L x) :
    Unary O L x (fun i => precision (f i)) :=
  (Unary.constant O hx 16).mul (hn.pow hx 3) hx

lemma Vec.rounded (h : Vec O L x a) (hx : Sized L x) (hn : Unary O L x f) :
    Vec O L x (fun i => coarse (a i)) := by
  have hp := ((hn.prec hx).binary hx).cast hx
  have hh := h.peak hx hn
  apply Vec.make hx hn
  intro κ p j w hw hi hc
  have ha := (h.pull p hi).get hw j hc
  exact ((hp.pull p hi).mul ha hw).edivNat ((hh.reindex p).after hi) hw

end
end BasisSampling.Program.Tape
