import OutputWord

/-! Compact interface for the final stacks of the two branches. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw

structure Answer where
  again : Bool
  left : Bits
  right : Bits

def Answer.bits (a : Answer) := report a.again a.left a.right
def Answer.store (a : Answer) := result a.again a.left a.right

variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}

def answer (u : Bits) (m : ℕ) : Option (Admissible I p r) → Answer
  | none => ⟨true,marks m,u⟩
  | some i => ⟨false,masks i.val 0 n,setBits (∅ : Subsets n)⟩

lemma answer_ok (u : Bits) (m : ℕ) (i : Option (Admissible I p r)) :
    Stream.Returns u m (answer u m i).store i := by
  cases i with
  | none => rfl
  | some i => exact ⟨false,rfl⟩

lemma Answer.bound (a : Answer) : a.left.length ≤ a.bits.length := by
  simp only [bits,report,List.length_cons,frame_length,List.length_reverse]
  omega

theorem extract {n : ι → ℕ} {I : ∀ i, Subsets (n i) → Prop} (hn : ∀ i, 0 < n i)
    {A : ι → Answer} (h : Computes (fun i => ask (I i)) L x (fun i => (A i).bits)) :
    ∃ (Q : Type) (_ : Fintype Q) (P : Block 3 Q) (u : ι → ℕ),
      Short L u ∧ ∀ i, ∃ t, t ≤ u i ∧
        Exec P (ask (I i)) (buffer (x i) false []) (A i).store t := by
  obtain ⟨hy,Q,hQ,T,f,hf,hT⟩ := h
  have ha := Short.below hy (g:=fun i => (A i).left.length) (fun i => (A i).bound)
  refine ⟨_,inferInstance,seqBlock T finish,_,
    hf.add (((Short.const L 3).mul ha).add (.const L 6)),?_⟩
  intro i
  obtain ⟨b,t,ht,he⟩ := hT i [] false
  exact ⟨_,Nat.add_le_add ht le_rfl,he.then_do
    (finish_exec (hn i) (I i) (A i).again b (A i).left (A i).right)⟩
end
end BasisSampling.Program.Tape
