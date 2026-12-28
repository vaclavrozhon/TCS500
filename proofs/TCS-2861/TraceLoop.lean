import ConditionalWord

/-! Running a deterministic loop on a sequence of encoded states.
Its head bit says whether another step is needed. The index used in
the proof need not be provided to the controller. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}

def flagged (n j : ℕ) (u : Bits) : Bits := decide (j<n) :: u

lemma trace_loop {Q : Type} (P : Block 3 Q) (D : Oracle) (v : Bits)
    (n a : ℕ) (states : ℕ → Bits)
    (step : ∀ j, j < n → ∀ b : Bool, ∃ (c : Bool) (t : ℕ), t ≤ a ∧
        Exec P D (work (flagged n j (states j)) v b)
          (work (flagged n (j+1) (states (j+1))) v c) t)
    (l j : ℕ) (e : j+l=n) (b : Bool) :
    ∃ (c : Bool) (t : ℕ), t ≤ (a+1)*l+1 ∧
      Iter haveBit P D (work (flagged n j (states j)) v b)
        (work (flagged n n (states n)) v c) t := by
  induction l generalizing j b with
  | zero =>
    have hj : j = n := by omega
    subst j
    refine ⟨b,1,by omega,.stop ?_⟩
    intro w
    change decide (n<n) = false
    simp
  | succ l ih =>
    have hj : j < n := by omega
    obtain ⟨c,t,ht,hp⟩ := step j hj b
    obtain ⟨d,u,hu,hq⟩ := ih (j+1) (by omega) c
    refine ⟨d,t+u+1,?_,.step ?_ hp hq⟩
    · rw [Nat.mul_succ]
      omega
    · intro w
      exact decide_eq_true hj

abbrev Stages (N : ι → ℕ) := (i : ι) × Fin (N i)
def trace (N : ι → ℕ) (s : ι → ℕ → Bits) (i : ι) (j : ℕ) :=
  flagged (N i) j (s i j)

theorem Computes.iterate {N : ι → ℕ} (s : ι → ℕ → Bits) (hn : Short L N)
    (start : Computes O L x (fun i => trace N s i 0))
    (done : Sized L (fun i => s i (N i)))
    (step : Computes (fun j : Stages N => O j.1) (fun j => L j.1)
      (fun j => trace N s j.1 j.2.val) (fun j => trace N s j.1 (j.2.val+1))) :
    Computes O L x (fun i => s i (N i)) := by
  obtain ⟨_,Q,hQ,P,u,hu,hP⟩ := step
  obtain ⟨a,b,ha⟩ := hu.clock
  have hp : Short L (fun i => poly a b (L i)) := ⟨a+1,b+1,fun _ => le_rfl⟩
  have cost := ((hp.add (.const L 1)).mul hn).add (.const L 1)
  have hc : Computes O L (fun i => trace N s i 0) (fun i => trace N s i (N i)) := by
    refine ⟨Short.add done (.const L 1),_,inferInstance,loop haveBit P,_,cost,?_⟩
    intro i v d
    have one : ∀ j, j < N i → ∀ b' : Bool, ∃ (c : Bool) (t : ℕ), t ≤ poly a b (L i) ∧
        Exec P (O i) (work (trace N s i j) v b') (work (trace N s i (j+1)) v c) t := by
      intro j hj b'
      let z : Stages N := ⟨i,⟨j,hj⟩⟩
      obtain ⟨c,t,ht,he⟩ := hP z v b'
      exact ⟨c,t,ht.trans (ha z),he⟩
    obtain ⟨c,t,ht,he⟩ := trace_loop P (O i) v (N i) (poly a b (L i)) (s i) one
      (N i) 0 (Nat.zero_add _) d
    exact ⟨c,t,ht,he.exec⟩
  exact (start.seq hc).tail
end
end BasisSampling.Program.Tape
