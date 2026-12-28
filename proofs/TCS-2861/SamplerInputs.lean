import EnumerateOrders

/-! A common input index for the two uniform computations. The
machine sees only the oracle and the word. The remaining fields
describe the inputs on which it is required to meet its bounds. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical

structure Instance where
  n : ℕ
  hn : 0 < n
  I : Subsets n → Prop
  p : Fin n → ℚ
  hm : matroid I
  hp : Promised I p

namespace Instance

variable (s : Instance)

def input := encode s.p
def oracle := ask s.I
def order := orderOf (independence s.I) s.p
lemma chain : MaxChain s.I s.p s.order :=
  order_maximal s.hn s.hm (independence_ok s.I) s.hp

def base := ref s.I s.p s.order
def basisFrame := condition s.hm (independence_ok s.I) s.base

lemma good : (Polar.frame s.base s.basisFrame).det ≠ 0 ∧ Stable s.base (Polar.frame s.base s.basisFrame) :=
  let h := conditioned s.hn s.hm (independence_ok s.I) s.hp s.chain s.base
  ⟨h.1,h.2.1⟩

def transition := counted s.hm s.hp s.chain s.base s.basisFrame s.good.1 s.good.2
def listing := orders s.hm (independence_ok s.I) s.p s.order
lemma unique : s.listing.Nodup := unique_orders s.hm (independence_ok s.I) s.p s.order
lemma full : ∀ i, i ∈ s.listing := all_orders s.hm (independence_ok s.I)

def repairTable := s.transition.table s.hm s.hp s.chain (precise s.input)
  s.listing s.unique s.full

lemma repair_width : Scale (s.input.length+2) 624 s.repairTable.bits :=
  trial_size s.base s.basisFrame s.hm s.hp s.chain s.good.1 s.good.2 s.listing s.unique s.full

def dim := dimension s.I s.p s.order
def layout := enumeration s.I s.p s.order

lemma slots {k : ℕ} (hk : Stream.Holds k) :
    widthOf s.p s.dim ≤ Stream.capacity k s.input.length :=
  Stream.room hk (explicitRule s.hm (independence_ok s.I) s.hp s.base
    s.basisFrame s.good.1 s.layout).work_le

def path {k : ℕ} (hk : Stream.Holds k) :=
  runPath s.hm (independence_ok s.I) s.base s.basisFrame s.layout (s.slots hk)
end Instance
end
end BasisSampling.Program.Tape
