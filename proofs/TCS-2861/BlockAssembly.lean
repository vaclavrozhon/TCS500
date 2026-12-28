import BlockLaw

/-! The flow construction only needs walks for intervals between
consecutive tight prefixes containing at least two elements. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Pieces
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n} {a b k : ℕ}
open Walk.Tensor

def base (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :
    Segment I p r a b := ⟨BitsDraw.ref I p r,fun _ _ => rfl⟩

lemma one_eq (ha : a ∈ tight I p r) (hb : b ∈ tight I p r) (he : b = a+1)
    (σ : Segment I p r a b) : σ = base I p r a b := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change σ.val.val i = r i
  by_cases h : (r i).val < a ∨ b ≤ (r i).val
  · exact σ.property i h
  · have u := side σ.val ha i
    have v := side σ.val hb i
    apply Fin.ext
    omega

lemma one (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (ha : a ∈ tight I p r) (hb : b ∈ tight I p r) (he : b = a+1) :
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a)) := by
  let _ : Unique (Segment I p r a b) := ⟨⟨base I p r a b⟩,one_eq ha hb he⟩
  have h : (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) = fun _ => 1 := by
    funext σ
    unfold partLaw
    rw [Fintype.sum_unique,Subsingleton.elim σ default,div_self (raw_pos hm hp hr _).ne']
  rw [h,show b-a=1 by omega]
  exact ⟨Walk.Tensor.Block.singleton⟩

lemma together (ha : a ≤ k) (hb : k ≤ b) (hk : k ∈ tight I p r)
    (u : Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=k)) (k-a)))
    (v : Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=k) (b:=b)) (b-k))) :
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a)) := by
  obtain ⟨u⟩ := u
  obtain ⟨v⟩ := v
  rw [show b-a = k-a+(b-k) by omega]
  exact ⟨Walk.Tensor.Block.relabeling (splitAt ha hb hk) (independent_parts ha hb hk) (u.join v)⟩

def Strict (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) (a b : ℕ) :=
  ∀ k, a < k → k < b → k ∉ tight I p r

def LocalWalks (I : Subsets n → Prop) (p : Fin n → ℚ) (r : Order n) :=
  ∀ a b, a ∈ tight I p r → b ∈ tight I p r → a+2 ≤ b → Strict I p r a b →
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a))

lemma assemble (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hw : LocalWalks I p r) (m : ℕ) (ha : a ∈ tight I p r) (hb : b ∈ tight I p r)
    (hab : a < b) (hle : b-a ≤ m) :
    Nonempty (Walk.Tensor.Block (partLaw (I:=I) (p:=p) (r:=r) (a:=a) (b:=b)) (b-a)) := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    by_cases he : b = a+1
    · exact one hm hp hr ha hb he
    by_cases hs : Strict I p r a b
    · exact hw _ _ ha hb (by omega) hs
    unfold Strict at hs
    push Not at hs
    obtain ⟨k,hk,hk',ht⟩ := hs
    exact together hk.le hk'.le ht (ih ha ht hk (by omega)) (ih ht hb hk' (by omega))

theorem global_chain (hn : 1 ≤ n) (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (hw : LocalWalks I p r) : Nonempty (BitsDraw.Chain I p r) := by
  have h := assemble hm hp hr hw n (a:=0) (by simp [tight]) (end_tight hm hp r)
    hn (by omega)
  rw [Nat.sub_zero] at h
  obtain ⟨c⟩ := h
  exact ⟨(Walk.Tensor.Block.relabeling (whole I p r) (whole_law hm hp hr) c).full⟩

end Pieces
end
end BasisSampling.Program
