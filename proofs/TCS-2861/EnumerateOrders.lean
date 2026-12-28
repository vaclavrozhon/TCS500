import AnswerWord

/-! A concrete enumeration for the correction branch. Enumerate
functions by their base-n digits and keep just the bijections
respecting the tight prefixes. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
    {U : Subsets n → Bool}

def number (i : Admissible I p r) : Fin (n^n) :=
  finFunctionFinEquiv i.val

def tryOrder (hm : matroid I) (ho : Agrees U I) (p : Fin n → ℚ) (r : Order n)
    (j : Fin (n^n)) : Option (Admissible I p r) :=
  let f := finFunctionFinEquiv.symm j
  if hb : Function.Bijective f then
    let a := Equiv.ofBijective f hb
    if he : ∀ k ∈ cutsZ U p r, pre a k = pre r k then
      some ⟨a,by unfold compatible; rwa [←cuts_eq hm ho]⟩
    else none
  else none

lemma recover_order (hm : matroid I) (ho : Agrees U I) (i : Admissible I p r) :
    tryOrder hm ho p r (number i) = some i := by
  unfold tryOrder number
  simp only [Equiv.symm_apply_apply,dif_pos i.val.bijective]
  have h : ∀ k ∈ cutsZ U p r, pre i.val k = pre r k := by
    rw [cuts_eq hm ho]
    exact i.property
  split
  · congr 1
    apply Subtype.ext
    ext j
    rfl
  · rename_i hn
    exact (hn h).elim

lemma order_number (hm : matroid I) (ho : Agrees U I)
    {j : Fin (n^n)} {i : Admissible I p r}
    (h : tryOrder hm ho p r j = some i) : number i = j := by
  unfold tryOrder at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact finFunctionFinEquiv.apply_symm_apply j
    · contradiction
  · contradiction

def orders (hm : matroid I) (ho : Agrees U I) (p : Fin n → ℚ) (r : Order n) :=
  (List.finRange (n^n)).filterMap (tryOrder hm ho p r)

lemma all_orders (hm : matroid I) (ho : Agrees U I) (i : Admissible I p r) :
    i ∈ orders hm ho p r :=
  List.mem_filterMap.mpr ⟨number i,List.mem_finRange _,recover_order hm ho i⟩

lemma unique_orders (hm : matroid I) (ho : Agrees U I) (p : Fin n → ℚ) (r : Order n) :
    (orders hm ho p r).Nodup := by
  unfold orders
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro j l i h k
  exact (order_number hm ho h).symm.trans (order_number hm ho k)
end
end BasisSampling.Program.Tape
