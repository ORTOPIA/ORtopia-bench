import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open WholeReference
set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section
namespace FinalOrder

-- F34, r = 7, all six positive joint outcomes. The reference permits
-- a negative last order. It cannot arrive by T but is still publicly observed.
abbrev index : Parameter := ⟨6,0,128⟩
def data : Input index where
  task := .optimize
  supply := .capacity
  demand := fun o => if o.val < 3 then 1 else 5/4
  capacity := fun o => if o.val % 3 = 0 then 1/4 else if o.val % 3 = 1 then 1 else 5/4
  mass := fun o => (if o.val < 3 then 3/4 else 1/4) * (if o.val % 3 = 0 then 1/2 else 1/4)
  upper := 1
  holding := 3/2
  lost := 1
  epochConstant := 72 / Real.log 4
  burn := 504
  epochLength := fun n => 72 * 4^(n+2) * 7

def lastOrder : Plan index :=
  fun h => if h.length = horizon index then -1 else 0

theorem atom (o : O index) : 0 ≤ data.demand o ∧ 0 ≤ data.capacity o ∧ 0 < data.mass o := by
  change Fin 6 at o
  fin_cases o <;> norm_num [data]

theorem accepted : (model index).accepts data := by
  refine ⟨trivial,?_,?_,by decide,by exact zero_le_one,?_,zero_le_one,atom,?_,?_,?_⟩
  · intro o
    exact ⟨⟨(atom o).2.1,trivial⟩,⟨(atom o).2.1,trivial⟩⟩
  · intro f
    cases f
  · change (0:ℝ) ≤ 3/2
    norm_num
  · norm_num [O,index,data,Fin.sum_univ_succ]
  · norm_num [O,index,data,Fin.sum_univ_succ,SupplyRule.delivery]
  · intro f
    cases f

theorem validPaths (n : ℕ) (h : List (Observation index)) (z : ℝ) (x : Pipeline index) :
    pathDefined data lastOrder n h z x := by
  induction n generalizing h z x with
  | zero => exact True.intro
  | succ n ih =>
    intro o
    exact ⟨⟨(atom o).2.1,trivial⟩,ih _ _ _⟩

theorem referenceOK : (model index).feasible data lastOrder := by
  refine ⟨validPaths _ _ _ _,?_⟩
  intro f
  cases f

theorem traceLength (os : List (O index)) (h : List (Observation index)) (z : ℝ)
    (x : Pipeline index) : (WholeReference.trace data lastOrder os h z x).length = h.length + os.length := by
  induction os generalizing h z x with
  | nil => rfl
  | cons o os ih =>
    rw [WholeReference.trace]
    simp only [ih,List.length_append,List.length_cons,List.length_nil]
    omega

theorem observedNegative :
    ∃ h, (model index).observe data lastOrder h = -1 := by
  let os : List (O index) := List.replicate (horizon index) 0
  let h := WholeReference.trace data lastOrder os [] 0 (fun _ => 0)
  have lo : os.length = horizon index := List.length_replicate _ _
  have lh : h.length = horizon index := by
    change (WholeReference.trace data lastOrder os [] 0 (fun _ => 0)).length = horizon index
    rw [traceLength,lo,List.length_nil,Nat.zero_add]
  have existsPath : ∃ l : List (O index), 0 < l.length ∧ l.length ≤ horizon index ∧
      h = WholeReference.trace data lastOrder l [] 0 (fun _ => 0) := by
    exact ⟨os,lo.symm ▸ (show 0 < horizon index by decide),lo.le,rfl⟩
  refine ⟨h,?_⟩
  dsimp only [model]
  rw [if_pos existsPath]
  exact if_pos lh

-- C01 applies to each reachable history. The zero fill in the submitted
-- observation map handles all remaining histories without using any DP claim.
theorem publicNonnegative (p : Parameter) (d : Input p)
    (x : (submitted p).Raw d) (hx : (submitted p).feasible d x)
    (h : List (Observation p)) : 0 ≤ (submitted p).observe d x h := by
  dsimp only [submitted]
  split
  · rename_i ok
    rcases ok with ⟨w,t,ht,eq⟩
    subst h
    exact hx.1 w t ht
  · exact le_rfl

end FinalOrder
open FinalOrder
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro claim
  obtain ⟨h,negative⟩ := observedNegative
  obtain ⟨x,ok,eq,_⟩ := ((claim index).2 data accepted _ _).mp ⟨lastOrder,referenceOK,rfl,rfl⟩
  have contra := publicNonnegative index data x ok h
  rw [eq,negative] at contra
  norm_num at contra
#print axioms verified
end
