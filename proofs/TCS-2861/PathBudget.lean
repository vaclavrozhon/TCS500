import PathController

/-! A common budget for the length of a state and the number of paths.
The coefficients of the starting inequalities are charged to the
length of their actual representation. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {σ τ : ∀ i, (s i).Perm}
open Geometry.Exact Geometry.Exact.Compute
variable {m n k b : ι → ℕ}

def capacity (m n : ℕ) := 2^((m+2*n+8)^2)

lemma path_capacity {m n j : ℕ} (hj : j ≤ n) : paths m j 0 ≤ capacity m n := by
  refine (paths_bound _ _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma growth_capacity {m n j : ℕ} (hj : j ≤ n) : (2*n+8)^j ≤ capacity m n := by
  have H := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=2*n+8)).le j
  rw [←pow_mul] at H
  refine H.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)

lemma form_budget {n : ℕ} (u : Row n) : u.Bounded (formWord u).length := by
  rw [formWord,frame_length]
  refine ⟨(rat_length _).mono (by omega),?_⟩
  intro i
  have h : (ratWord (u.coef i)).length ≤ (tab (fun j => ratWord (u.coef j))).length :=
    length_in_rows _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact (rat_length _).mono (by omega)

lemma deck_budget {m n : ℕ} (p : ArrayOf n m) (i : Fin m) :
    (p i).Bounded (deckWord p).length :=
  (form_budget _).mono (length_in_rows _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

lemma packet_length {q : ∀ i, Packet (m i)}
    (hm : Short L m) (hn : Short L (fun i => (q i).dim)) (hk : Short L (fun i => (q i).degree))
    (hb : Short L b) (h : ∀ i, (q i).Limited (b i)) (hz : Small L (fun i => (q i).code)) :
    Sized L (fun i => packetWord (q i)) := by
  apply sized_frame
  · exact Deck.bounded hn hm hb (fun i => (h i).1)
  apply sized_frame
  · exact Deck.bounded hn hk hb (fun i => (h i).2.1)
  exact sized_frame (rat_short hb (fun i => (h i).2.2)) hz.sized

lemma trace_length {p : ∀ i, ArrayOf (n i) (m i)}
    (hm : Short L m) (hn : Short L n) (hp : Sized L (fun i => deckWord (p i)))
    (hs : Short L (fun i => capacity (m i) (n i))) (hz : Small L f) (hj : ∀ i, g i ≤ n i) :
    Sized L (fun i => packetWord (Packet.step^[g i] (Packet.start (p i) (f i)))) := by
  have H := fun i => Packet.trace_shape (p i) (f i) (g i) (hj i)
  apply packet_length hm
    (hn.below (fun i => (H i).1.le.trans (Nat.sub_le _ _)))
    (hn.below (fun i => (H i).2.le.trans (hj i)))
    ((hp.add (.const L 1)).mul (hs.below (fun i => growth_capacity (m:=m i) (hj i))))
  · intro i
    exact Packet.limit_trace (deck_budget (p i)) (f i) (g i) (hj i)
  · exact hz.below (fun i => Packet.code_le (Packet.start (p i) (f i)) (g i))

lemma Unary.pathCount (h : Unary O L x n) (hx : Sized L x) (hm : Unary O L x m)
    (hs : Short L (fun i => capacity (m i) (n i))) :
    Unary O L x (fun i => paths (m i) (n i) 0) := by
  apply Computes.smallNat _ hx (hs.below (fun i => path_capacity (le_refl _)))
  apply h.forValue hx (fun i j => paths (m i) j 0) _ (Small.ofShort hs)
  · exact fun _ _ hj => path_capacity hj
  · intro κ p j hj w hw hi hc hv
    have r := Natural.radixSize (hi.seq (hm.reindex p)) hc hw
    apply (hv.times r hw).congr
    intro i; rw [paths_back,Nat.zero_add]
  · exact Natural.const O hx 1

end
end BasisSampling.Program.Tape
