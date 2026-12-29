import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def prev {n : Nat} {α : Type} (initial : α) (f : Fin n → α) (t : Fin n) : α :=
  match h : t.val with
  | 0 => initial
  | m+1 => f ⟨m,by have := t.isLt; omega⟩
theorem asPrev {n : Nat} {α : Type} (map : α → ℝ)
    (initial : α) (f : Fin n → α) (t : Fin n) :
    (if t.val = 0 then map initial else ∑ h, if h.val+1 = t.val then map (f h) else 0) =
    map (prev initial f t) := by
  rcases t with ⟨_|m,hm⟩
  · simp [prev]
  · simp only [Nat.succ_ne_zero,if_false]
    rw [Finset.sum_eq_single (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n)]
    · simp [prev]
    · intro j _ h
      have hn : j.val+1 ≠ m+1 := fun he => h (Fin.ext (Nat.succ.inj he))
      exact if_neg hn
    · simp
def b (u : Bool) : ℝ := if u then 1 else 0
variable {p : Parameter} (d : Input p) (x : Decision p)
def pack : (submitted p).Raw d := ⟨x.toPlan,x.fee⟩

theorem agree : feasible d x ↔ (submitted p).feasible d (pack d x) := by
  have bPrev (i : UnitId p) (t : Period p) :=
    asPrev b (d.initiallyOn i) (x.committed i) t
  have rPrev (i : UnitId p) (t : Period p) :=
    asPrev (fun z => z) (d.initialPower i) (x.generated i) t
  unfold b at bPrev
  unfold pack submitted
  simp only [bPrev,rPrev]
  have dec (u : Bool) : u = false ∨ u = true := by cases u <;> simp
  constructor
  · rintro ⟨h,z⟩
    refine ⟨fun _ _ => dec _,fun _ _ => dec _,fun _ _ => dec _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
        fun t => (z t).1,fun t => (z t).2,fun i t k hk => (h i t).1 k hk.1 hk.2⟩
    · exact fun i t => (h i t).2.2.2.2.2.2.2.2.2.2.1
    · exact fun i t => (h i t).2.2.2.2.2.2.2.2.2.2.2
    · exact fun i t => (h i t).2.2.2.2.2.2.2.2.2.1
    · exact fun i t => (h i t).2.1
    · exact fun i t => (h i t).2.2.1
    · exact fun i t => (h i t).2.2.2.1
    · exact fun i t => (h i t).2.2.2.2.1
    · exact fun i t => (h i t).2.2.2.2.2.1
    · exact fun i t => (h i t).2.2.2.2.2.2.1
    · exact fun i t => (h i t).2.2.2.2.2.2.2.1
    · exact fun i t => (h i t).2.2.2.2.2.2.2.2.1
  · rintro ⟨_,_,_,g,a,f,onE,up,down,ru,rd,lo,le,hi,load,res,fee⟩
    exact ⟨fun i t => ⟨fun k h l => fee i t k ⟨h,l⟩,onE i t,up i t,down i t,ru i t,
      rd i t,lo i t,le i t,hi i t,f i t,g i t,a i t⟩,fun t => ⟨load t,res t⟩⟩

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨pack d x,(agree d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨⟨x.1,x.2⟩,(agree d ⟨x.1,x.2⟩).mpr h,rfl,rfl⟩

#print axioms verified
