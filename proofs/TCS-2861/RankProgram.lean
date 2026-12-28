import MaskWord

/-! Computing rank in the tape model. The program visits each
element once, retaining it if it belongs to the requested set and
the oracle accepts the enlarged independent set. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Minimize

def observed (D : Oracle) {n : ℕ} (S : Subsets n) : Bool := D (setBits S)

def scanned (D : Oracle) {n : ℕ} (S : Subsets n) (j : ℕ) :=
  extendList (observed D) S ((List.finRange n).drop (n-j))

lemma scan_next (D : Oracle) {n : ℕ} (S : Subsets n) (j : ℕ) (hj : j < n) :
    let k : Fin n := ⟨n-(j+1),by omega⟩
    let A := scanned D S j
    let T := insert k A
    scanned D S (j+1) = if k ∈ S ∧ D (setBits T) = true then T else A := by
  dsimp only [scanned]
  rw [List.drop_eq_getElem_cons (show n-(j+1) < (List.finRange n).length by
    rw [List.length_finRange]; omega),show n-(j+1)+1 = n-j by omega,
    List.getElem_finRange,extendList]
  rfl

namespace Mask
variable {S : ∀ i, Subsets (f i)}

lemma count (h : Mask O L x S) (hx : Sized L x) :
    Signed O L x (fun i => ((S i).card : ℤ)) := by
  let a := fun i j => if j ∈ S i then (1:ℤ) else 0
  have t : Table O L x (fun i j => intWord (a i j)) := by
    apply Table.make hx (h.dimension hx)
    intro κ p j w hw hi hc
    have mb := (h.pull p hi).mem hw j hc
    apply ((mb.pickInt hw (Signed.constant _ hw 1) (Signed.constant _ hw 0)).word hw).congr
    intro i; simp [a]
  apply (t.sumInt hx (h.dimension hx)).congr
  intro i
  simp [a,sum_ite_mem]

lemma scan (h : Mask O L x S) (hx : Sized L x) :
    Mask O L x (fun i => extendList (observed (O i)) (S i) (List.finRange (f i))) := by
  have hn := h.dimension hx
  have e : Mask O L x (fun i => scanned (O i) (S i) (f i)) := by
    apply hn.forNat hx (fun i j => setBits (scanned (O i) (S i) j))
    · apply (Computes.congr (Mask.empty hn hx))
      intro i
      unfold scanned
      rw [Nat.sub_zero,List.drop_eq_nil_of_le (by simp),extendList]
    · intro κ p j _
      simpa only [Sized,setBits,List.length_ofFn] using hn.short.reindex p
    · intro κ p j hj w hw hi hc hs
      let k := fun t => (⟨f (p t)-(j t+1),by have := hj t; omega⟩ : Fin (f (p t)))
      have hk := ((hn.reindex p).after hi).sub hc.succ hw
      have ha : Mask (fun t => O (p t)) (fun t => L (p t)) w
          (fun t => scanned (O (p t)) (S (p t)) (j t)) := hs
      have en := ha.put hw k hk
      have mb := (h.pull p hi).mem hw k hk
      have yes := mb.two (Computes.ask en) hw (· && ·)
      apply (Computes.choose yes hw en hs).congr
      intro i
      rw [scan_next _ _ _ (hj i)]
      simp only [Bool.and_eq_true,decide_eq_true_eq,k]
      split <;> rfl
  apply Computes.congr e
  intro i; simp [scanned]

lemma rank (h : Mask O L x S) (hx : Sized L x) :
    Signed O L x (fun i => (rankQuery (observed (O i)) (S i) : ℤ)) :=
  (h.scan hx).count hx
end Mask
end
end BasisSampling.Program.Tape
