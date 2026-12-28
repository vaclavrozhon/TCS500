import OrderIndices

/-! Testing an index by sorting its digits within blocks. A valid
order is fixed by this operation. Conversely, if the sorted positions
are the given digits, the index encodes an admissible order. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}

namespace Instance
variable (s : Instance)

def decoded (j : s.Index) := tryOrder s.hm (independence_ok s.I) s.p s.order j

def arranged (j : s.Index) :=
  sortKey s.hm (independence_ok s.I) s.p s.order (finFunctionFinEquiv.symm j)

lemma section_eq (a : s.Perm) (i : Fin s.n) :
    sectionNumber s i = sectionOf s.fixedCuts (a.val i).val := by
  rw [sectionNumber,cuts_eq s.hm (independence_ok s.I)]
  unfold sectionOf
  congr 1
  ext k
  rw [mem_filter,mem_filter]
  apply and_congr_right
  intro hk
  have he : (a.val i).val < k ↔ (s.order i).val < k := by
    rw [←mem_pre,←mem_pre,a.property k hk]
  exact ⟨fun h => le_of_not_gt (fun z => h.not_gt (he.mp z)),
    fun h => le_of_not_gt (fun z => h.not_gt (he.mpr z))⟩

lemma sorted_number (a : s.Perm) : s.arranged (number a) = a := by
  let key := fun i => toLex (sectionNumber s i,a.val i)
  have he : StrictMono (key ∘ a.val.symm) := by
    intro i j hij
    simp only [Function.comp_apply,key,s.section_eq a,Equiv.apply_symm_apply,Prod.Lex.toLex_lt_toLex]
    have h : sectionOf s.fixedCuts i.val ≤ sectionOf s.fixedCuts j.val := by
      exact card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (mem_filter.mp hx).2.trans (Fin.le_def.mp hij.le)⟩)
    exact h.eq_or_lt.elim (fun h => .inr ⟨h,hij⟩) Or.inl
  have hs : a.val.symm = Tuple.sort key :=
    Tuple.eq_sort_iff.mpr ⟨he.monotone,fun i j h e => ((he h).ne e).elim⟩
  apply Subtype.ext
  unfold arranged number
  rw [Equiv.symm_apply_apply]
  change (Tuple.sort key).symm = _
  rw [←hs,Equiv.symm_symm]

lemma decoded_number (a : s.Perm) : s.decoded (number a) = some a :=
  recover_order s.hm (independence_ok s.I) a

lemma number_decoded (j : s.Index) {a : s.Perm} (h : s.decoded j = some a) :
    number a = j := order_number s.hm (independence_ok s.I) h

lemma decoded_eq (j : s.Index) :
    s.decoded j =
      if ∀ k, ((s.arranged j).val k).val = (finFunctionFinEquiv.symm j k).val
      then some (s.arranged j) else none := by
  split
  · rename_i h
    have r : number (s.arranged j) = j := by
      unfold number
      rw [←Equiv.eq_symm_apply]
      exact funext (fun k => Fin.ext (h k))
    exact (congrArg s.decoded r.symm).trans (s.decoded_number _)
  · rename_i h
    cases e : s.decoded j with
    | none => rfl
    | some a =>
      have he := s.number_decoded j e
      exfalso
      apply h
      rw [←he,s.sorted_number,number,Equiv.symm_apply_apply]
      intro k; rfl
end Instance
end
end BasisSampling.Program.Tape
