import BootGrid

/-! Add unused independent coordinates after the coordinates of the
walk. The same assignments to the first coordinates give identical
answers at every precision, including a request for more bits. -/
namespace BasisSampling.Geometry.Exact.Binary.Plan
open MeasureTheory Compute Set
variable {a b n : ℕ} {α : Type}

def extra (h : a ≤ n) : Fin a ⊕ Fin (n-a) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

def reserve (t : Plan a α) (h : a ≤ n) : Plan n α :=
  chain (extra h) t (fun i => leaf i)

lemma reserve_depth (t : Plan a α) (h : a ≤ n) : (t.reserve h).depth ≤ t.depth :=
  depth_chain (extra h) t (fun i => leaf i) (l:=0) le_rfl (fun _ => le_rfl)

lemma reserve_probe (t : Plan a α) (h : a ≤ n) (x : Grid n b) :
    (t.reserve h).probe x = t.probe (fun i => x (Fin.castLE h i)) := by
  rw [reserve,chain_probe]
  change ((t.probe (fun i => x (Fin.castLE h i))).bind fun i => some i) = _
  cases t.probe (fun i => x (Fin.castLE h i)) <;> rfl

theorem reserve_law [Fintype α] (t : Plan a α) (h : a ≤ n) :
    (t.reserve h).chance = t.chance := by
  classical
  funext w
  rw [reserve,chance_chain]
  have hs (i : α) : (leaf (n:=n-a) i).chance w = if i = w then 1 else 0 := by
    by_cases hw : i = w <;> simp [chance,region,answer,hw,vol,measureReal_def,unit_measure]
  simp [hs]

end BasisSampling.Geometry.Exact.Binary.Plan
