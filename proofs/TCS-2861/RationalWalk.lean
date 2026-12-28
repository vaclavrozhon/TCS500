import RationalTiles

/-! Common integer counts for the actual transition probabilities.
Their existence and the mixing and correction laws are proved here.
This does not yet bound the cost of computing the counts. -/
namespace BasisSampling.Geometry
noncomputable section
namespace Exact
open scoped Classical
open MeasureTheory Set Filter Topology
variable {ι κ : Type}

lemma RatVal.ratio {x : ℝ} (h : RatVal x) (hx : 0 ≤ x) :
    ∃ a b : ℕ, 0 < b ∧ (a:ℝ) = b*x := by
  obtain ⟨q,rfl⟩ := h
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hx
  have hp : (0:ℝ) ≤ q.num := by
    have := (le_div_iff₀ hd).mp hx
    simpa using this
  have hn : 0 ≤ q.num := by exact_mod_cast hp
  refine ⟨q.num.toNat,q.den,q.den_pos,?_⟩
  have ht : (q.num.toNat:ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [ht,Rat.cast_def,mul_div_cancel₀ _ hd.ne']

lemma common [Fintype ι] (f : ι → ℝ) (hr : ∀ i, RatVal (f i)) (hp : ∀ i, 0 ≤ f i) :
    ∃ (B : ℕ) (w : ι → ℕ), 0 < B ∧ ∀ i, (w i:ℝ) = B*f i := by
  choose a b hb he using fun i => (hr i).ratio (hp i)
  let B := ∏ i, b i
  have hd (i : ι) : b i ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  choose c hc using hd
  refine ⟨B,fun i => a i*c i,Finset.prod_pos (fun i _ => hb i),?_⟩
  intro i
  rw [hc i,Nat.cast_mul,Nat.cast_mul,he i]
  ring

end Exact
end
end BasisSampling.Geometry

open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Polar
open scoped Classical
variable {n : ℕ} {I : Subsets n → Prop} {p : Fin n → ℚ} {r : Order n}
open MeasureTheory
open Geometry Geometry.Exact

lemma radius_rat (m : ℕ) : RatVal (radius m) :=
  RatVal.one.div ((show RatVal 8 from ⟨8,by norm_num⟩).mul ((RatVal.nat m).pow 2))

lemma center_rat (m : ℕ) (i : Axis I p r) : RatVal (center (Axis I p r) m i) :=
  (show RatVal 2 from ⟨2,by norm_num⟩).mul (radius_rat m)

lemma rational_kernel (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (i j : Admissible I p r) : RatVal (kernel τ c i j) := by
  let K := tiles τ (frame τ c)
  let H := rounded τ (frame τ c)
  let M := joint K (center _ (N p)) (radius (N p))
  let L := 2 * vol H * cubeVol (Axis I p r) (radius (N p))
  have ht := tiling hm hp hr τ hn
  have h (x y : Admissible I p r) :
      RatVal (transfer (K x) (K y) (center _ (N p)) (radius (N p))) :=
    transfer_rational (rational_tile hm hp τ c x) (rational_tile hm hp τ c y)
      (ht.compact x) (ht.compact y) (center_rat (N p)) (radius_rat _)
  have hM (x y) : RatVal (M x y) := (h x y).add (h y x)
  have h₂ : RatVal 2 := ⟨2,by norm_num⟩
  have hL : RatVal L := (h₂.mul (rational_size hm hp hr τ c hn)).mul
    ((h₂.mul (radius_rat (N p))).pow _)
  change RatVal (completed (stationary I p r) M L i j)
  unfold completed
  apply RatVal.add ((hM i j).div hL)
  split
  · exact (rational_stationary i).sub ((RatVal.sum _ _ (fun k _ => hM i k)).div hL)
  · exact .zero

theorem concrete_chain (hm : matroid I) (hp : Promised I p) (hr : MaxChain I p r)
    (τ : Admissible I p r) (c : Choice I p r) (hn : (frame τ c).det ≠ 0)
    (hs : Stable τ (frame τ c)) :
    ∃ z : BitsDraw.Chain I p r, z.W = kernel τ c ∧ z.φ = (inverseGap p:ℝ)⁻¹ := by
  let α := Admissible I p r
  let f (z : α × α) := kernel τ c z.1 z.2 / stationary I p r z.1
  have hw := flow hm hp hr τ c hn hs
  have h (z : α × α) : RatVal (f z) :=
    (rational_kernel hm hp hr τ c hn _ _).div (rational_stationary _)
  obtain ⟨B,w,hB,he⟩ := common f h fun z => div_nonneg (hw.nn _ _) (hw.pos _).le
  exact ⟨⟨_,_,hw,le_rfl,B,hB,fun i j => w (i,j),fun i j => he (i,j)⟩,rfl,rfl⟩

theorem chain_exists (hm : matroid I) (hp : Promised I p) :
    let r := chainOrder I p
    let τ := BitsDraw.ref I p r
    ∃ (c : Choice I p r) (z : BitsDraw.Chain I p r),
      (frame τ c).det ≠ 0 ∧ Stable τ (frame τ c) ∧ z.W = kernel τ c ∧
        z.φ = (inverseGap p:ℝ)⁻¹ := by
  intro r τ
  have hr : MaxChain I p r := maximal_order hm hp
  obtain ⟨_,c,_,_,hn,hs,_⟩ := conditioning hm hp hr τ
  obtain ⟨z,hz⟩ := concrete_chain hm hp hr τ c hn hs
  exact ⟨c,z,hn,hs,hz⟩

end Polar
end
end BasisSampling.Program
