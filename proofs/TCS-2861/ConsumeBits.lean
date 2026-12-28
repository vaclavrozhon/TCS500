import InspectWord

/-! A loop driven by the length of a string. The accumulator
may remember the full input or any part required later. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

abbrev Steps (z : ι → Bits) := Stages (fun i => (z i).length)
def pending (z : ι → Bits) (s : ι → ℕ → Bits) (i : ι) (j : ℕ) :=
  frame ((z i).drop j) (s i j)

lemma Computes.checkList (h : Computes O L x (fun i => frame (y i) (z i)))
    (hx : Sized L x) :
    Computes O L x (fun i => decide (0 < (y i).length) :: frame (y i) (z i)) := by
  apply (h.left.nonempty.push hx h).congr
  intro i
  cases y i <;> rfl

lemma stage_tick {s : ι → ℕ → Bits}
    (hs : Sized (fun j : Steps z => L j.1) (fun j => pending z s j.1 j.2.val))
    (h : Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => pending z s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => trace (fun i => (z i).length) (pending z s) j.1 j.2.val)
      (fun j => trace (fun i => (z i).length) (pending z s) j.1 (j.2.val+1)) := by
  have hp := Computes.refl (fun j : Steps z => O j.1) hs
  have he := hp.left.tail.pair h hs
  have hh : Sized (fun j : Steps z => L j.1)
      (fun j => trace (fun i => (z i).length) (pending z s) j.1 j.2.val) :=
    Short.add hs (.const _ 1)
  apply (Computes.refl (fun j : Steps z => O j.1) hh).tail.seq
  apply (he.checkList hs).congr
  intro j
  simp only [trace,flagged,pending,List.tail_drop,List.length_drop,tsub_pos_iff_lt]

theorem Computes.consume (hz : Computes O L x z) (hx : Sized L x) (s : ι → ℕ → Bits)
    (start : Computes O L x (fun i => s i 0))
    (hs : Sized (fun j : Steps z => L j.1) (fun j => s j.1 j.2.val))
    (hd : Sized L (fun i => s i (z i).length))
    (step : Computes (fun j : Steps z => O j.1) (fun j => L j.1)
      (fun j => pending z s j.1 j.2.val) (fun j => s j.1 (j.2.val+1))) :
    Computes O L x (fun i => s i (z i).length) := by
  have old : Sized (fun j : Steps z => L j.1) (fun j => pending z s j.1 j.2.val) := by
    apply sized_frame _ hs
    exact (Short.reindex hz.size Sigma.fst).below (fun j => by simp)
  have last : Sized L (fun i => pending z s i (z i).length) := by
    apply sized_frame _ hd
    exact Short.below hz.size (fun i => by simp)
  have first : Computes O L x (fun i => trace (fun j => (z j).length) (pending z s) i 0) := by
    apply ((hz.pair start hx).checkList hx).congr
    intro i
    simp [trace,flagged,pending]
  have h := Computes.iterate (pending z s) hz.size first last (stage_tick old step)
  exact h.right
end
end BasisSampling.Program.Tape
