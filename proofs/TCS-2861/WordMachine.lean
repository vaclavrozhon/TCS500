import FamilyBounds

/-! A uniform word transformation has a finite controller independent
of the index. On both entry and exit, stack one carries the word.
Stack three may already contain data belonging to the caller. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def work (u v : Bits) (b : Bool) := four [] u [] v [] b

def Sized (L : ι → ℕ) (x : ι → Bits) := Short L (fun i => (x i).length)

def Computes (O : ι → Oracle) (L : ι → ℕ) (x y : ι → Bits) :=
  Sized L y ∧
  ∃ (Q : Type) (_ : Fintype Q) (T : Block 3 Q) (cost : ι → ℕ),
    Short L cost ∧ ∀ (i : ι) (v : Bits) (b : Bool), ∃ (w : Bool) (t : ℕ),
      t ≤ cost i ∧ Exec T (O i) (work (x i) v b) (work (y i) v w) t

namespace Computes

lemma size (h : Computes O L x y) : Sized L y := h.1

lemma reindex (h : Computes O L x y) (e : κ → ι) :
    Computes (fun i => O (e i)) (fun i => L (e i)) (fun i => x (e i))
      (fun i => y (e i)) := by
  obtain ⟨hy,Q,hQ,T,f,hf,hT⟩ := h
  exact ⟨Short.reindex hy e,Q,hQ,T,fun i => f (e i),hf.reindex e,fun i => hT (e i)⟩

lemma enlarge (h : Computes O f x y) (hf : Short L f) : Computes O L x y := by
  obtain ⟨hy,Q,hQ,T,u,hu,hT⟩ := h
  exact ⟨Short.trans hy hf,Q,hQ,T,u,hu.trans hf,hT⟩

lemma refl (O : ι → Oracle) (hx : Sized L x) : Computes O L x x := by
  let op : Atomic 3 := fun _ _ _ => (idle 3,.wait)
  refine ⟨hx,Unit,inferInstance,atom op,fun _ => 1,.const L 1,
    fun i v b => ⟨b,1,le_rfl,?_⟩⟩
  apply exec_atom
  intro r
  exact store_eq (fun _ => rfl) rfl rfl rfl

lemma seq (h : Computes O L x y) (k : Computes O L y z) : Computes O L x z := by
  obtain ⟨_,Q,hQ,T,u,hu,hT⟩ := h
  obtain ⟨hz,R,hR,U,v,hv,hU⟩ := k
  refine ⟨hz,_,inferInstance,seqBlock T U,_,hu.add hv,?_⟩
  intro i w b
  obtain ⟨c,t,ht,he⟩ := hT i w b
  obtain ⟨d,s,hs,hf⟩ := hU i w c
  exact ⟨d,t+s,Nat.add_le_add ht hs,he.then_do hf⟩

lemma congr (h : Computes O L x y) (he : ∀ i, y i = z i) : Computes O L x z :=
  (funext he : y = z) ▸ h

end Computes
end
end BasisSampling.Program.Tape
