import SaveInput

/-! Composition with two results. We save the input only once.
The time includes all stack operations, even when either output
is the empty word. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma sized_frame (hx : Sized L x) (hy : Sized L y) :
    Sized L (fun i => frame (x i) (y i)) := by
  unfold Sized at *
  simp only [frame_length]
  exact ((((Short.const L 2).mul hx).add (.const L 1)).add hy)

theorem Computes.pair (h : Computes O L x y) (k : Computes O L x z)
    (hx : Sized L x) : Computes O L x (fun i => frame (y i) (z i)) := by
  obtain ⟨hy,Q,hQ,T,u,hu,hT⟩ := h
  obtain ⟨hz,R,hR,U,v,hv,hU⟩ := k
  have ha := ((Short.const L 5).mul hx).add (.const L 3)
  have hc := (((Short.const L 6).mul hx).add ((Short.const L 3).mul hy)).add (.const L 5)
  have hd := ((Short.const L 4).mul hy).add (.const L 3)
  refine ⟨sized_frame hy hz,_,inferInstance,
    seqBlock save (seqBlock T (seqBlock swap (seqBlock U assemble))),
    _,ha.add (hu.add (hc.add (hv.add hd))),?_⟩
  intro i w b
  obtain ⟨c,t,ht,he⟩ := hT i (frame (x i) w) b
  obtain ⟨d,s,hs,hf⟩ := hU i (frame (y i).reverse w) c
  have e := (save_exec (O i) b (x i) w).then_do
    (he.then_do ((swap_exec (O i) c (x i) (y i) w).then_do
      (hf.then_do (assemble_exec (O i) d (y i) (z i) w))))
  exact ⟨d,_,Nat.add_le_add le_rfl (Nat.add_le_add ht
    (Nat.add_le_add le_rfl (Nat.add_le_add hs le_rfl))),e⟩
end
end BasisSampling.Program.Tape
