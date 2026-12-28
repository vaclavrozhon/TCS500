import TrialProgram

/-! A right-to-left scan with a column table as state. The logical
order is the increasing order of free prefixes, so folding from the
right permits an earlier successful trial to overwrite a later one. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program.Tape
noncomputable section
open Pass
variable {ι κ : Type} {L f g : ι → ℕ} {O : ι → Oracle} {x y z : ι → Bits}
open Rare BitsDraw Polar Minimize
open scoped Classical
variable {s : ι → Instance}
variable {c d : ∀ i, (s i).Columns} {σ : ∀ i, Order (f i)}

lemma list_axes (s : Instance) :
    axes s.I s.p s.order = List.ofFn s.layout.symm := by
  apply List.Pairwise.eq_of_mem_iff (r:=(· < ·))
  · exact (Finset.sortedLT_sort (univ : Finset s.AxisIndex)).pairwise
  · apply List.pairwise_ofFn.mpr
    exact (s.active.orderIsoOfFin rfl).strictMono
  · intro j
    exact iff_of_true (mem_axes j)
      (List.mem_ofFn.mpr ⟨s.layout j,s.layout.symm_apply_apply j⟩)

def lastAxes (s : Instance) (r : s.AxisIndex → s.Columns → s.Columns)
    (d : s.Columns) (j : ℕ) :=
  ((List.ofFn s.layout.symm).drop (s.dim-j)).foldr r d

lemma lastAxes_step (s : Instance) (r : s.AxisIndex → s.Columns → s.Columns)
    (d : s.Columns) (j : ℕ) (hj : j < s.dim) :
    lastAxes s r d (j+1) =
      r (s.layout.symm ⟨s.dim-(j+1),by change s.dim-(j+1) < s.dim; omega⟩) (lastAxes s r d j) := by
  unfold lastAxes
  rw [List.drop_eq_getElem_cons (show s.dim-(j+1) < (List.ofFn s.layout.symm).length from by
    rw [List.length_ofFn]; change s.dim-(j+1) < s.dim; omega),List.foldr_cons,List.getElem_ofFn]
  rw [show s.dim-(j+1)+1 = s.dim-j by omega]

lemma StoredColumns.scan (v : StoredColumns (fun i => (s i).oracle) L x d)
    (h : Computes (fun i => (s i).oracle) L x (fun i => (s i).input)) (hx : Sized L x)
    (r : ∀ i, (s i).AxisIndex → (s i).Columns → (s i).Columns)
    (step : ∀ {κ : Type} (p : κ → ι) (j : ∀ t, (s (p t)).AxisIndex)
        (a : ∀ t, (s (p t)).Columns) {w : κ → Bits},
      Sized (fun i => L (p i)) w →
      Computes (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => x (p i)) →
      Unary (fun i => (s (p i)).oracle) (fun i => L (p i)) w (fun i => (j i).val) →
      StoredColumns (fun i => (s (p i)).oracle) (fun i => L (p i)) w a →
      StoredColumns (fun i => (s (p i)).oracle) (fun i => L (p i)) w
        (fun i => r (p i) (j i) (a i))) :
    StoredColumns (fun i => (s i).oracle) L x
      (fun i => (axes (s i).I (s i).p (s i).order).foldr (r i) (d i)) := by
  have hd := h.dimensionOf hx
  let t := fun i j => lastAxes (s i) (r i) (d i) j
  have hh : Computes (fun i => (s i).oracle) L x
      (fun i => columnsWord (s i) (t i (s i).dim)) := by
    apply hd.forNat hx (fun i j => columnsWord (s i) (t i j))
    · apply Computes.congr v
      intro i
      have he : (List.ofFn (s i).layout.symm).length = (s i).dim := List.length_ofFn
      simp only [t,lastAxes,Nat.sub_zero,List.drop_eq_nil_of_le (le_of_eq he),List.foldr_nil]
    · intro κ p j _
      exact columns_size (c:=fun i => t (p i) (j i)) ((h.dim hx).short.reindex p)
        (hd.short.reindex p)
    · intro κ p j hj w hw hi hc hs
      have e := hi.seq (h.reindex p)
      let k := fun i => (⟨(s (p i)).dim-(j i+1),by have := hj i; omega⟩ : Fin (s (p i)).dim)
      have hk := (e.dimensionOf hw).sub hc.succ hw
      have u := step p _ (fun i => t (p i) (j i)) hw hi (e.axisLength hw k hk) hs
      apply Computes.congr u
      intro i
      unfold t
      rw [lastAxes_step _ _ _ _ (hj i)]
      rfl
  apply hh.congr
  intro i
  simp [list_axes,t,lastAxes]
end
end BasisSampling.Program.Tape
