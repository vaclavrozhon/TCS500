import FieldProgram

/-! Indexed access to variable-length tables over Fin n. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def tab {n : ℕ} (a : Fin n → Bits) := rows (List.ofFn a)

def Table (O : ι → Oracle) (L : ι → ℕ) (x : ι → Bits) {f : ι → ℕ}
    (a : (i : ι) → Fin (f i) → Bits) :=
  Computes O L x (fun i => tab (a i))

namespace Table
variable {a : (i : ι) → Fin (f i) → Bits}

lemma read (h : Table O L x a) (hx : Sized L x)
    (j : ∀ i, Fin (f i)) (hj : Unary O L x (fun i => (j i).val)) :
    Computes O L x (fun i => a i (j i)) := by
  let k := fun i => (⟨(j i).val,by simp⟩ : Fin (List.ofFn (a i)).length)
  apply (Computes.nth (l:=fun i => List.ofFn (a i)) h hx k hj).congr
  intro i; simp [k]

lemma make (hx : Sized L x) (hn : Unary O L x f)
    (field : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, Fin (f (p t))) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => O (p i)) (fun i => L (p i)) w (fun i => (j i).val) →
      Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i) (j i))) :
    Table O L x a := by
  apply Fields.make (l:=fun i => List.ofFn (a i)) _ hx (hn.congr (by simp))
  intro κ p j w hw hi hc
  let k := fun t => (⟨(j t).val,by simpa using (j t).isLt⟩ : Fin (f (p t)))
  apply (field p k hw hi hc).congr
  intro i; simp [k]

lemma size (h : Table O L x a) : Sized L (fun i => tab (a i)) := Computes.size h

lemma pull (h : Table O L x a) (p : κ → ι) {w : κ → Bits}
    (hi : Computes (fun i => O (p i)) (fun i => L (p i)) w (fun i => x (p i))) :
    Table (fun i => O (p i)) (fun i => L (p i)) w (fun i => a (p i)) :=
  hi.seq (Computes.reindex h p)

end Table
end
end BasisSampling.Program.Tape
