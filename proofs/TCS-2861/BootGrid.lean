import CounterPower

/-! The initialization program starts in precisely the store left by
the ordinary branch of the rare coin, and ends ready to roll. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def prepare : Atomic 3 := fun _ _ _ => (![.keep,.push false,.keep,.keep],.wait)
def request : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.push true],.wait)

lemma prepare_one (O : Oracle) (x : Bits) :
    Exec (atom prepare) O (buffer x false []) (buffer (false::x) false []) 1 := by
  apply exec_atom
  intro w
  refine store_eq ?_ rfl rfl rfl
  intro i; fin_cases i <;> rfl

lemma request_one (O : Oracle) (x : Bits) (m : ℕ) :
    Exec (atom request) O (four (marks m) x [] [] [] false)
      (state x false m []) 1 := by
  apply exec_atom
  intro w
  refine store_eq ?_ rfl rfl rfl
  intro i; fin_cases i <;> rfl

def bootTime (k L : ℕ) := 2+(growTime k L+(2+1))

lemma boot_poly (k : ℕ) : Bounded (bootTime k) :=
  (Bounded.const 2).add ((grow_poly k).add (.const 3))

theorem boot (k : ℕ) : ∃ (Q : Type) (_ : Fintype Q) (H : Block 3 Q),
    ∀ (O : Oracle) (x : Bits), Exec H O (buffer x false [])
      (state x false (capacity k x.length) []) (bootTime k x.length) := by
  obtain ⟨Q,hQ,U,hU⟩ := grow_block k
  refine ⟨_,inferInstance,seqBlock (twice prepare)
    (seqBlock U (seqBlock (twice strip) (atom request))),fun O x => ?_⟩
  let m := capacity k x.length
  have ha := (prepare_one O x).then_do (prepare_one O (false::x))
  have hb := (stripExec O (marks m) (false::x)).then_do (stripExec O (marks m) x)
  exact ha.then_do ((hU O x).then_do (hb.then_do (request_one O x m)))

end Stream
end
end BasisSampling.Program
