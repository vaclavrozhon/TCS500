import FactorProgram

/-! A complete projection of a path state. The dimensions and the
number of factors are known from the counter in the outer loop. -/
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

def packetWord {m : ℕ} (q : Packet m) :=
  frame (deckWord q.p) (frame (deckWord q.a) (frame (ratWord q.scale) (bin q.code)))

lemma packet_build {q : ∀ i, Packet (m i)} (hx : Sized L x)
    (p : Deck O L x (fun i => (q i).p)) (a : Deck O L x (fun i => (q i).a))
    (u : Fraction O L x (fun i => (q i).scale)) (z : Natural O L x (fun i => (q i).code)) :
    Computes O L x (fun i => packetWord (q i)) :=
  Computes.pair p (Computes.pair a (Computes.pair (u.word hx) z hx) hx) hx

lemma Computes.movePacket (hx : Sized L x) (hm : Unary O L x m)
    (hn : Unary O L x n) (hk : Unary O L x k)
    (p : ∀ i, ArrayOf (n i+1) (m i)) (a : ∀ i, ArrayOf (n i+1) (k i))
    (u : ι → ℚ) (z : ι → ℕ)
    (h : Computes O L x (fun i => packetWord (⟨n i+1,k i,p i,a i,u i,z i⟩ : Packet (m i)))) :
    Computes O L x (fun i => packetWord
      (Packet.step (⟨n i+1,k i,p i,a i,u i,z i⟩ : Packet (m i)))) := by
  have P : Deck O L x p := h.left
  have A : Deck O L x a := h.right.left
  have Y : Fraction O L x u := h.right.right.left.fraction
  have Z : Natural O L x z := h.right.right.right
  let j := fun i => Compute.address (m i) (k i) (z i)
  let d := fun i => orient (m i) (k i) (z i)
  let t := fun i => flags (m i) (k i) (z i)
  have D := Z.side hm hk hx
  have J := Z.rowId hm hk hx
  have E := P.ends hx hn hm D
  have C := E.get hx j J
  have G := E.first hx hn hm.succ j J
  have R := Z.ratio hm hk hx A
  have S := D.pickRat hx R (R.neg hx)
  have U : Fraction O L x (fun i => multiplier (p i) (a i) (d i) (j i) (t i)) := by
    apply (G.pickRat hx S (.constant _ hx 0)).congr
    intro i
    simp [multiplier,d,t]
  refine packet_build hx ?_ ?_ ?_ ?_
  · exact P.faceTable hx hn hm C
  · exact Z.newFactors hm hk hx A hn C
  · exact Y.mul U hx
  · exact Z.div (Natural.radixSize hm hk hx) hx

lemma decomposition_packet (q : ∀ i, Packet (m i)) (h : ∀ i, 0 < (q i).dim) :
    ∃ (d : ι → ℕ) (p : ∀ i, ArrayOf (d i+1) (m i))
      (a : ∀ i, ArrayOf (d i+1) (q i).degree),
    ∀ i, q i = ⟨d i+1,(q i).degree,p i,a i,(q i).scale,(q i).code⟩ := by
  have H (i : ι) : ∃ (d : ℕ) (p : ArrayOf (d+1) (m i)) (a : ArrayOf (d+1) (q i).degree),
      q i = ⟨d+1,(q i).degree,p,a,(q i).scale,(q i).code⟩ := by
    have e := h i
    generalize q i = r at *
    obtain ⟨_|r,k,p,a,s,z⟩ := r
    · exact False.elim (Nat.lt_irrefl _ e)
    · exact ⟨r,p,a,rfl⟩
  choose d p a he using H
  exact ⟨d,p,a,he⟩

lemma Computes.packetStep {q : ∀ i, Packet (m i)} (h : Computes O L x (fun i => packetWord (q i)))
    (hx : Sized L x) (hm : Unary O L x m) (hn : Unary O L x (fun i => (q i).dim))
    (hk : Unary O L x (fun i => (q i).degree)) (hq : ∀ i, 0 < (q i).dim) :
    Computes O L x (fun i => packetWord (q i).step) := by
  obtain ⟨d,p,a,e⟩ := decomposition_packet q hq
  have hd : Unary O L x d := by
    apply (hn.sub (Unary.constant O hx 1) hx).congr
    intro i; rw [e]; simp
  refine (Computes.movePacket hx hm hd hk p a (fun i => (q i).scale) (fun i => (q i).code)
    (h.congr (fun i => congrArg packetWord (e i)))).congr ?_
  intro i
  exact congrArg (fun r : Packet (m i) => packetWord r.step) (e i).symm

end
end BasisSampling.Program.Tape
