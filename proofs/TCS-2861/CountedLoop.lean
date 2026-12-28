import Unpack

/-! Counted iteration with random access to the initial input. The
body receives the original input, a unary index and the current data.
The stored index increases by one at every successful iteration. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare

def SmallTrace (L f : ι → ℕ) (s : ι → ℕ → Bits) :=
  ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i ≤ f (p i)) →
    Sized (fun i => L (p i)) (fun i => s (p i) (j i))

def cellWord (x : ι → Bits) (s : ι → ℕ → Bits) (i : ι) (j : ℕ) :=
  frame (x i) (frame (marks j) (s i j))

lemma marks_size (hf : Short L f) : Sized L (fun i => marks (f i)) := by
  simpa only [Sized,marks,List.length_replicate] using hf

theorem Unary.forNat (hf : Unary O L x f) (hx : Sized L x) (s : ι → ℕ → Bits)
    (start : Computes O L x (fun i => s i 0)) (bounded : SmallTrace L f s)
    (body : ∀ {κ : Type} (p : κ → ι) (j : κ → ℕ), (∀ i, j i < f (p i)) →
      ∀ {w : κ → Bits}, Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w j →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => s (p i) (j i)) →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => s (p i) (j i+1))) :
    Computes O L x (fun i => s i (f i)) := by
  let z := fun i => marks (f i)
  let a := cellWord x s
  have he (i : ι) : (z i).length = f i := List.length_replicate
  let p : Steps z → ι := Sigma.fst
  let j : Steps z → ℕ := fun t => t.2.val
  have hj : ∀ t, j t < f (p t) := fun t => (he t.1) ▸ t.2.isLt
  have hi : Computes O L x (fun i => a i 0) :=
    (Computes.refl O hx).pair ((Computes.constant O hx []).pair start hx) hx
  have hs : Sized (fun t => L (p t)) (fun t => a (p t) (j t)) :=
    sized_frame (Short.reindex hx p) (sized_frame
      (marks_size ((hf.short.reindex p).below (fun t => (hj t).le)))
      (bounded p j (fun t => (hj t).le)))
  have hd : Sized L (fun i => a i (z i).length) := by
    simp only [he]
    exact sized_frame hx (sized_frame (marks_size hf.short) (bounded id f (fun _ => le_rfl)))
  let w := fun t => pending z a (p t) (j t)
  have hw : Sized (fun t => L (p t)) w := by
    apply sized_frame _ hs
    exact (Short.reindex (Computes.size hf) p).below (fun t => by simp [z])
  have ht := (Computes.refl (fun t => O (p t)) hw).right
  have hc : Unary (fun t => O (p t)) (fun t => L (p t)) w j := ht.right.left
  have h := body p j hj hw ht.left hc ht.right.right
  have step := ht.left.pair (Computes.pair hc.succ h hw) hw
  have done := Computes.consume hf hx a hi hs hd step
  change Computes O L x (fun i => a i (z i).length) at done
  simp only [he] at done
  exact done.right.right

end
end BasisSampling.Program.Tape
