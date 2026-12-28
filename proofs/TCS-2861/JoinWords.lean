import SavedBits

/-! Concatenate the preserved input and the fresh bit row on the
actual controller. This routine is also useful for reading the
integer draw in the rare branch. -/
open Atlas500.GroupC AtlasA Finset
namespace BasisSampling.Program
noncomputable section
namespace Stream
open BitsDraw Rare Pass
open Geometry Geometry.Exact Geometry.Exact.Compute Geometry.Exact.Binary Geometry.Exact.Binary.Plan
open scoped Classical

def flagOff : Atomic 3 := fun _ _ _ => (![.keep,.keep,.keep,.pop],.wait)
def takeNext (b : Bool) : Atomic 3 := fun x _ _ =>
  let t := Edit.push ((x (if b then 1 else 2)).getD false)
  (if b then ![.keep,.pop,.keep,t] else ![.keep,.keep,.pop,t],.wait)
def activeRow (b : Bool) := nonempty (if b then 1 else 2)
def removeRow (b : Bool) := loop (activeRow b) (atom (takeNext b))
def joinRows := seqBlock (atom flagOff)
  (seqBlock (removeRow true) (seqBlock (removeRow false) backAll))
def joinTime (n m : ℕ) := 4*(n+m)+4

def loading (b : Bool) (x y v : Bits) : Store 3 :=
  if b then four [] x y v [] false else four [] [] x v [] false

variable (O : Oracle)

lemma off_exec (x y : Bits) :
    Exec (atom flagOff) O (state x false 0 y) (four [] x y [] [] false) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ rfl rfl rfl
  intro j; fin_cases j <;> rfl

lemma take_exec (b : Bool) (i : Bool) (x y v : Bits) :
    Exec (atom (takeNext b)) O (loading b (i::x) y v) (loading b x y (i::v)) 1 := by
  apply exec_atom
  intro r
  refine store_eq ?_ ?_ ?_ ?_ <;> try (cases b <;> rfl)
  intro j; fin_cases j <;> cases b <;> rfl

lemma take_iter (b : Bool) (x y v : Bits) :
    Iter (activeRow b) (atom (takeNext b)) O (loading b x y v)
      (loading b [] y (x.reverse++v)) (2*x.length+1) := by
  induction x generalizing v with
  | nil => exact .stop (fun _ => by cases b <;> rfl)
  | cons i x ih =>
    have h := Iter.step (g:=activeRow b) (fun _ => by cases b <;> rfl)
      (take_exec O b i x y v) (ih (i::v))
    simpa [show 1+(2*x.length+1)+1 = 2*(x.length+1)+1 by omega] using h

theorem join_exec (x y : Bits) :
    Exec joinRows O (state x false 0 y) (buffer (x++y) false [])
      (joinTime x.length y.length) := by
  have ha := (take_iter O true x y []).exec
  simp only [List.append_nil] at ha
  have hb := (take_iter O false y [] x.reverse).exec
  have hc := (backIter O true [] [] [] (y.reverse++x.reverse)).exec
  simp only [List.length_append,List.length_reverse,List.reverse_append,
    List.reverse_reverse,List.append_nil] at hc
  rw [show joinTime x.length y.length = 1+((2*x.length+1)+
    ((2*y.length+1)+(2*(y.length+x.length)+1))) by unfold joinTime; omega]
  exact (off_exec O x y).then_do (ha.then_do (hb.then_do hc))
end Stream
end
end BasisSampling.Program
