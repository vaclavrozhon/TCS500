import SamplerInputs

/-! The exact input and output words for an ordinary deterministic
computation. The input specifies an instance and its bit history.
The length of the history determines the precision. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
open Geometry.Exact.Binary Geometry.Exact.Binary.Plan

structure Ordinary (k : ℕ) where
  s : Instance
  l : ℕ
  digits : Prefix (Stream.capacity k s.input.length) (l+1)

namespace Ordinary

variable {k : ℕ} (u : Ordinary k)

def size := u.s.input.length+u.l+1
def word := Stream.saved u.s.input u.digits
def reply (hk : Stream.Holds k) :=
  answer u.word (Stream.capacity k u.s.input.length) (u.s.path hk (u.l+1) u.digits)

def Task (hk : Stream.Holds k) := Computes (fun i : Ordinary k => i.s.oracle)
  size word (fun i => (i.reply hk).bits)

lemma input_bound (k : ℕ) : Sized (size (k:=k)) word := by
  obtain ⟨a,b,h⟩ := (Stream.input_poly k).majorant
  refine ⟨a+1,b+1, fun i => le_trans ?_ (h i.size)⟩
  change (word i).length ≤ Stream.inputBound k i.size
  rw [word,Stream.length_saved]
  unfold Stream.inputBound Stream.capacity size
  gcongr <;> omega

theorem implement (hk : Stream.Holds k) (ht : Task hk) :
    ∃ (Q : Type) (_ : Fintype Q) (F : Block 3 Q) (a b : ℕ),
      ∀ s : Instance, Stream.OnWord F (s.path hk) a b := by
  obtain ⟨Q,hQ,F,f,hf,hF⟩ := extract
    (n:=fun i : Ordinary k => i.s.n) (I:=fun i => i.s.I) (A:=fun i => i.reply hk)
    (fun i => i.s.hn) ht
  obtain ⟨a,b,h⟩ := hf.clock
  refine ⟨Q,hQ,F,a,b,?_⟩
  intro s l x
  let i : Ordinary k := ⟨s,l,x⟩
  obtain ⟨t,ht,he⟩ := hF i
  exact ⟨(i.reply hk).store,t,he,answer_ok _ _ _,ht.trans (h i)⟩

end Ordinary
end
end BasisSampling.Program.Tape
