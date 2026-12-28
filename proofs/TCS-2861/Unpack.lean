import ReadSize

/-! Splitting data fields in the self-delimiting input on the actual tapes. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma Computes.unpack (h : Computes O L x (fun i => pack (y i) ++ z i))
    (hx : Sized L x) : Computes O L x y ∧ Computes O L x z := by
  have hh : Computes O L x
      (fun i => List.replicate (y i).length true ++ false::(y i ++ z i)) := by
    simpa only [pack,List.append_assoc,List.cons_append] using h
  have hf := hh.header
  have hw : Computes O L x (fun i => y i ++ z i) := by
    apply (hh.dropBy hf.succ hx).congr
    intro i
    rw [← List.singleton_append,← List.append_assoc]
    convert List.drop_left (l₁:=List.replicate (y i).length true ++ [false]) (l₂:=y i ++ z i) using 2
    simp
  constructor
  · apply (hw.takeBy hf hx).congr
    exact fun i => List.take_left
  · apply (hw.dropBy hf hx).congr
    exact fun i => List.drop_left

lemma Computes.code (h : Computes O L x (fun i => codeNat (f i) ++ y i))
    (hx : Sized L x) :
    Computes O L x (fun i => bin (f i)) ∧ Computes O L x y :=
  Computes.unpack (y:=fun i => bin (f i)) h hx

lemma Computes.rational {r : ι → ℚ}
    (h : Computes O L x (fun i => ratBits (r i) ++ z i)) (hx : Sized L x) :
    Computes O L x (fun i => [decide ((r i).num < 0)]) ∧
    Computes O L x (fun i => bin (r i).num.natAbs) ∧
    Computes O L x (fun i => bin (r i).den) ∧ Computes O L x z := by
  have hh : Computes O L x (fun i => decide ((r i).num < 0) ::
      (codeNat (r i).num.natAbs ++ (codeNat (r i).den ++ z i))) := by
    simpa only [ratBits,intBits,List.append_assoc,List.cons_append] using h
  obtain ⟨hn,hd⟩ := hh.uncons.code hx
  exact ⟨hh.head,hn,hd.code hx⟩

end
end BasisSampling.Program.Tape
