import AxisProgram

/-! A ray coordinate is the difference of two membership bits.
We query positions through masks, with an empty match when the
index is outside the ground set. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}


lemma permuted_bit {n : ℕ} (σ : Order n) (S : Subsets n) (k : ℕ) :
    Minimize.bitAt σ S k = if (S.filter (fun t => (σ t).val = k)).Nonempty then 1 else 0 := by
  by_cases h : k < n
  · have hh : (S.filter (fun t => (σ t).val = k)).Nonempty ↔ σ.symm ⟨k,h⟩ ∈ S := by
      constructor
      · rintro ⟨t,ht⟩
        obtain ⟨hs,he⟩ := mem_filter.mp ht
        have eq : σ t = ⟨k,h⟩ := Fin.ext he
        rwa [←eq,Equiv.symm_apply_apply]
      · intro ht
        exact ⟨_,mem_filter.mpr ⟨ht,by simp⟩⟩
    simp [Minimize.bitAt,h,hh]
  · have hh : ¬(S.filter (fun t => (σ t).val = k)).Nonempty := by
      rintro ⟨t,ht⟩
      exact h ((mem_filter.mp ht).2 ▸ (σ t).isLt)
    simp [Minimize.bitAt,h,hh]

lemma Positions.bitValue {σ : ∀ i, Order (f i)} (h : Positions O L x σ)
    (hx : Sized L x) {S : ∀ i, Subsets (f i)} (hs : Mask O L x S) (hk : Unary O L x g) :
    Signed O L x (fun i => Minimize.bitAt (σ i) (S i) (g i)) := by
  let A := fun i => (S i).filter (fun t => (σ i t).val = g i)
  have he : Mask O L x A := by
    apply (hs.dimension hx).vector hx (fun i t => decide (t ∈ A i))
    intro κ p j w hw hi hc
    have mem := (hs.pull p hi).mem hw j hc
    have eq := (h p j hw hi hc).equal ((hk.reindex p).after hi) hw
    apply (mem.two eq hw (· && ·)).cong
    intro i; simp [A]
  apply ((he.any hx).pickInt hx (Signed.constant _ hx 1) (Signed.constant _ hx 0)).congr
  intro i; simp [permuted_bit,A]

abbrev Instance.Perm (s : Instance) := Admissible s.I s.p s.order
abbrev Instance.Columns (s : Instance) := Choice s.I s.p s.order

lemma Positions.rayValue {τ : ∀ i, (s i).Perm} (h : Positions O L x (fun i => (τ i).val))
    (hx : Sized L x) {S : ∀ i, Subsets (s i).n} (hs : Mask O L x S)
    (j : ∀ i, (s i).AxisIndex) (hj : Unary O L x (fun i => (j i).val)) :
    Signed O L x (fun i => rayZ (τ i) (S i) (j i)) :=
  (h.bitValue hx hs (hj.sub (Unary.constant O hx 1) hx)).sub (h.bitValue hx hs hj) hx

lemma ray_entry (s : Instance) (τ σ : s.Perm) (i j : s.AxisIndex) :
    rayZ τ (pre σ.val j.val) i = intTransform τ σ i j := by
  apply Int.cast_injective (α:=ℝ)
  rw [rayZ_eq,ray_pre s.hm s.hp,←int_map]
  rfl

lemma Positions.change {τ σ : ∀ i, (s i).Perm} (h : Positions O L x (fun i => (τ i).val))
    (u : Positions O L x (fun i => (σ i).val)) (hx : Sized L x)
    (hn : Unary O L x (fun i => (s i).n))
    (a b : ∀ i, (s i).AxisIndex) (ha : Unary O L x (fun i => (a i).val))
    (hb : Unary O L x (fun i => (b i).val)) :
    Signed O L x (fun i => intTransform (τ i) (σ i) (a i) (b i)) :=
  (Positions.rayValue (τ:=τ) h hx (u.prefixMask hx hn hb) a ha).congr
    (fun i => ray_entry (s i) _ _ _ _)
end
end BasisSampling.Program.Tape
