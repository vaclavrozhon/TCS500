import BitOps

/-! Conditional execution. Each branch need only work on the inputs
that reach it. It may rely on the corresponding promise. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

lemma choose_bound {p : ι → Bool}
    (ht : Short (fun i : {i // p i = true} => L i) (fun i => f i))
    (hf : Short (fun i : {i // p i = false} => L i) (fun i => f i)) :
    Short L f := by
  obtain ⟨a,b,t⟩ := ht.clock
  obtain ⟨c,d,u⟩ := hf.clock
  refine ⟨a+c+1,b+d+1,fun i => ?_⟩
  change _ ≤ poly (a+c) (b+d) (L i)
  cases h : p i with
  | false => exact (u ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl)
  | true => exact (t ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl)

def Restricted (O : ι → Oracle) (L : ι → ℕ) (x y : ι → Bits) (p : ι → Prop) :=
  Computes (fun i : { i // p i } => O i) (fun i => L i) (fun i => x i) (fun i => y i)

lemma dispatch {p : ι → Bool}
    (ht : Restricted O L x y (fun i => p i = true))
    (hf : Restricted O L x y (fun i => p i = false)) :
    Computes O L (fun i => p i::x i) y := by
  obtain ⟨hy,Q,hQ,T,u,hu,hT⟩ := ht
  obtain ⟨hz,R,hR,U,v,hv,hU⟩ := hf
  obtain ⟨a,b,ha⟩ := hu.clock
  obtain ⟨c,d,hc⟩ := hv.clock
  have bound : Short L (fun i => poly (a+c) (b+d) (L i)) :=
    ⟨a+c+1,b+d+1,fun _ => le_rfl⟩
  refine ⟨choose_bound (p:=p) hy hz,_,inferInstance,
    branch haveBit (seqBlock (atom dropBit) T) (seqBlock (atom dropBit) U),_,
    ((Short.const L 1).add bound).add (.const L 1),?_⟩
  intro i w r
  dsimp only
  cases h : p i with
  | true =>
    obtain ⟨s,t,hle,e⟩ := hT ⟨i,h⟩ w r
    have hu' : t ≤ poly (a+c) (b+d) (L i) :=
      hle.trans ((ha ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl))
    exact ⟨s,_,Nat.add_le_add (Nat.add_le_add le_rfl hu') le_rfl,
      exec_branch_left (fun _ => rfl) ((drop_exec (O i) r [] (x i) [] w true).then_do e)⟩
  | false =>
    obtain ⟨s,t,hle,e⟩ := hU ⟨i,h⟩ w r
    have hu' : t ≤ poly (a+c) (b+d) (L i) :=
      hle.trans ((hc ⟨i,h⟩).trans (Rare.mon_poly (by omega) (by omega) le_rfl))
    exact ⟨s,_,Nat.add_le_add (Nat.add_le_add le_rfl hu') le_rfl,
      exec_branch_right (fun _ => rfl) ((drop_exec (O i) r [] (x i) [] w false).then_do e)⟩

theorem Computes.casesOnBit {p : ι → Bool} (h : Computes O L x (fun i => [p i]))
    (hx : Sized L x) (ht : Restricted O L x y (fun i => p i = true))
    (hf : Restricted O L x y (fun i => p i = false)) : Computes O L x y := by
  have hc : Computes O L x (fun i => p i::false::x i) := (h.pair (Computes.refl O hx) hx).tail
  apply hc.seq
  apply dispatch (p:=p)
  · have hs : Sized (fun i : {i // p i = true} => L i) (fun i => false::x i) :=
      (Short.reindex hx Subtype.val).add (.const _ 1)
    exact (Computes.refl (fun i : {i // p i = true} => O i) hs).tail.seq ht
  · have hs : Sized (fun i : {i // p i = false} => L i) (fun i => false::x i) :=
      (Short.reindex hx Subtype.val).add (.const _ 1)
    exact (Computes.refl (fun i : {i // p i = false} => O i) hs).tail.seq hf
end
end BasisSampling.Program.Tape
