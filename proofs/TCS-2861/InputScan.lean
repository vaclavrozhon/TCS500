import SmallNat

/-! Locating a selected rational input field and the trailing
random bits. The controller does not need to be told the number
of coordinates or the length of the input. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare
variable {s : ι → Instance}

def fields (u : Instance) := List.ofFn (fun j => ratBits (u.p j))
def rest (u : Instance) (z : Bits) (j : ℕ) := ((fields u).drop j).flatten ++ z

lemma next_field (u : Instance) (z : Bits) (j : Fin u.n) :
    rest u z j.val = ratBits (u.p j) ++ rest u z (j.val+1) := by
  have hj : j.val < (fields u).length := by simp [fields]
  unfold rest
  rw [List.drop_eq_getElem_cons hj,List.flatten_cons,List.append_assoc]
  simp [fields]

lemma rest_le (u : Instance) (z : Bits) (j : ℕ) :
    (rest u z j).length ≤ (u.input ++ z).length := by
  have eq := congrArg List.flatten (List.take_append_drop j (fields u))
  rw [List.flatten_append] at eq
  unfold rest
  rw [List.length_append,List.length_append]
  apply Nat.add_le_add_right
  change _ ≤ (codeNat u.n ++ (fields u).flatten).length
  rw [List.length_append,←eq,List.length_append]
  omega

lemma Computes.ground (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) :
    Unary O L x (fun i => (s i).n) ∧
    Computes O L x (fun i => rest (s i) (z i) 0) := by
  have hh : Computes O L x (fun i => codeNat (s i).n ++ rest (s i) (z i) 0) := by
    simpa only [Instance.input,encode,rest,fields,List.drop_zero,List.append_assoc] using h
  obtain ⟨hb,hr⟩ := hh.code hx
  refine ⟨hb.smallNat hx (Short.below h.size ?_),hr⟩
  intro i
  rw [List.length_append]
  exact (dimension_le (s i).p).trans (Nat.le_add_right _ _)

lemma Computes.skipFields (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) (hj : Unary O L x f) (he : ∀ i, f i ≤ (s i).n) :
    Computes O L x (fun i => rest (s i) (z i) (f i)) := by
  apply hj.forNat hx (fun i j => rest (s i) (z i) j) (h.ground hx).2
  · intro κ p j _
    exact (Short.reindex h.size p).below (fun t => rest_le _ _ _)
  · intro κ p j hj w hw _ _ hs
    let a := fun t => (⟨j t,(hj t).trans_le (he (p t))⟩ : Fin (s (p t)).n)
    have hh := hs.congr (fun t => next_field (s (p t)) (z (p t)) (a t))
    exact (hh.rational hw).2.2.2

lemma Computes.trailing (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) : Computes O L x z := by
  apply (h.skipFields hx (h.ground hx).1 (fun _ => le_rfl)).congr
  intro i
  unfold rest
  rw [List.drop_eq_nil_of_le (by simp [fields]),List.flatten_nil,List.nil_append]

lemma Computes.coordinate (h : Computes O L x (fun i => (s i).input ++ z i))
    (hx : Sized L x) (j : ∀ i, Fin (s i).n) (hj : Unary O L x (fun i => (j i).val)) :
    Computes O L x (fun i => [decide (((s i).p (j i)).num < 0)]) ∧
    Computes O L x (fun i => bin ((s i).p (j i)).num.natAbs) ∧
    Computes O L x (fun i => bin ((s i).p (j i)).den) := by
  have hs := h.skipFields hx hj (fun i => (j i).isLt.le)
  have hh := (hs.congr (fun i => next_field (s i) (z i) (j i))).rational hx
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

end
end BasisSampling.Program.Tape
