import AxisScan

/-! A scan over the two free indices and both signs. The running
table represents the first winning trial in the suffix scanned so
far, with the original table as the fallback. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

namespace Instance
abbrev Attempt (s : Instance) := Trial s.I s.p s.order
def offer (s : Instance) (c : s.Columns) (u : s.Attempt) (d : s.Columns) :=
  let v := candidate s.hm (independence_ok s.I) s.base c u
  if wins (independence s.I) s.base c v then v else d

def sweep (s : Instance) (c : s.Columns) (j : s.AxisIndex) (b : Bool) (d : s.Columns) :=
  (axes s.I s.p s.order).foldr (fun k a => s.offer c (j,b,k) a) d

def advance (s : Instance) (c : s.Columns) :=
  (pivot s.hm (independence_ok s.I) s.base c).getD c

lemma first_offer (s : Instance) (c : s.Columns) (l : List s.Attempt) :
    l.foldr (s.offer c) c =
      ((l.find? fun u => wins (independence s.I) s.base c
        (candidate s.hm (independence_ok s.I) s.base c u)).map
        (candidate s.hm (independence_ok s.I) s.base c)).getD c := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.foldr_cons,List.find?_cons,ih]
    cases h : wins (independence s.I) s.base c
      (candidate s.hm (independence_ok s.I) s.base c u) <;> simp [offer,h]

lemma advance_eq (s : Instance) (c : s.Columns) :
    s.advance c = (axes s.I s.p s.order).foldr
      (fun j a => s.sweep c j true (s.sweep c j false a)) c := by
  rw [advance,pivot,←s.first_offer]
  simp only [trials,List.foldr_flatMap,List.foldr_cons,List.foldr_nil,List.foldr_map,sweep]

lemma forward (s : Instance) (n : ℕ) (c : s.Columns) :
    search s.hm (independence_ok s.I) s.base (n+1) c =
      s.advance (search s.hm (independence_ok s.I) s.base n c) := by
  induction n generalizing c with
  | zero =>
    rw [search,search]
    unfold advance
    cases pivot s.hm (independence_ok s.I) s.base c <;> rfl
  | succ n ih =>
    simp only [search]
    cases e : pivot s.hm (independence_ok s.I) s.base c with
    | none => simp [advance,e]
    | some a => exact ih a

end Instance
end
end BasisSampling.Program.Tape
