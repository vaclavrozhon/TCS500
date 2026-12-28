import CorrectionInput

/-! Composition of the two single-word specifications with the
verified sampling algorithm and the oracle machine of the question. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

theorem reduce_to_computations {k : ℕ} (hk : Stream.Holds k)
    (h : Ordinary.Task hk) (g : Repair.Task) : Atlas500.GroupC.TCS2861 := by
  obtain ⟨Q,hQ,F,a,b,hF⟩ := Ordinary.implement hk h
  obtain ⟨R,hR,T,K,hT⟩ := Repair.implement g
  apply reduce_to_words F T k a b K hk
  intro n hn I p hm hp
  let s : Instance := ⟨n,hn,I,p,hm,hp⟩
  exact ⟨fun _ => hF s,s.listing,s.unique,s.full,hT s⟩

theorem sufficient (h : ∀ k (hk : Stream.Holds k), Ordinary.Task hk)
    (g : Repair.Task) : Atlas500.GroupC.TCS2861 := by
  obtain ⟨k,hk⟩ := Stream.accommodates
  exact reduce_to_computations hk (h k hk) g
end
end BasisSampling.Program.Tape
