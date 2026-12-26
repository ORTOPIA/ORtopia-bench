import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
namespace Mile
open WholeReference Finset
abbrev p : Parameter := ⟨2,1,1,0⟩
abbrev A : Site p := 0
abbrev B : Site p := 1
def length (i j : Site p) : ℝ := if i=j then 0 else 1
def d : Input p where
  parent := fun _ => 0
  pickup := fun _ => A
  dropoff := fun _ => B
  qty := fun _ => 1
  parentQty := fun _ => 1
  release := fun _ => 0
  deadline := fun _ => 600
  loadTime := fun _ => 1
  unloadTime := fun _ => 1
  origin := fun _ => A
  available := fun _ => 0
  capacity := fun _ => 15
  docks := fun _ => 1
  travel := length
  distance := length
  setup := 1
  penalty := 0
def first : Visit p := ⟨A,1,0,0,2,[.pickup 0 0]⟩
def last : Visit p := ⟨B,1,3,3,5,[.delivery 0]⟩
def back : Visit p := ⟨A,1,6,6,7,[]⟩
def trip : Plan p := fun _ => [first,last,back]
def witness : Plan p × (Lot p → Truck p) × (Lot p → ℕ) × (Truck p → ℕ → ℕ) ×
    (Truck p → ℕ → ℕ) × (Lot p → ℝ) × (Order p → ℝ) × (Truck p → ℕ → List (Lot p)) :=
  (trip,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 5,fun _ => 5,
    fun _ i => if i=1 then [0] else [])
theorem good : (gold p).accepts d := by
  norm_num [gold,model,d,length,A,B,p,Site,Order,Truck,Lot,Fin.forall_fin_succ,
    Fin.exists_fin_succ,Fin.sum_univ_succ]
theorem all {α : Type} (x : α) (xs : List α) (f : Fin (x::xs).length → Prop) :
    (∀ i,f i) ↔ f ⟨0,by simp⟩ ∧ ∀ i : Fin xs.length,f i.succ := Fin.forall_fin_succ
theorem any {α : Type} (x : α) (xs : List α) (f : Fin (x::xs).length → Prop) :
    (∃ i,f i) ↔ f ⟨0,by simp⟩ ∨ ∃ i : Fin xs.length,f i.succ := Fin.exists_fin_succ
theorem total {α β : Type} [AddCommMonoid β] (x : α) (xs : List α) (f : Fin (x::xs).length → β) :
    (∑ i,f i) = f ⟨0,by simp⟩ + ∑ i : Fin xs.length,f i.succ := Fin.sum_univ_succ f
theorem lastNil {α : Type} (f : Fin ([]:List α).length → Prop) : (∀ i,f i) ↔ True :=
  iff_true_intro fun i => Fin.elim0 i
theorem noneNil {α : Type} (f : Fin ([]:List α).length → Prop) : (∃ i,f i) ↔ False :=
  iff_false_intro fun ⟨i,_⟩ => Fin.elim0 i
theorem zeroNil {α β : Type} [AddCommMonoid β] (f : Fin ([]:List α).length → β) :
    (∑ i,f i) = 0 := by change (∑ i : Fin 0,f i) = 0; simp
theorem sumOne {n : ℕ} (f : Fin n → ℝ) (h : n=1) :
    (∑ i,f i) = f ⟨0,by omega⟩ := by subst n; simp
theorem sumZero {n : ℕ} (f : Fin n → ℝ) (h : n=0) :
    (∑ i,f i) = 0 := by subst n; simp
theorem yes : (submitted p).feasible d witness := by
  unfold submitted
  dsimp only [witness,trip,first,last,back,List.foldl,List.append,List.length]
  norm_num [all,any,total,lastNil,noneNil,zeroNil,trip,first,last,back,List.get,d,length,A,B,p,Site,Lot,Truck,Order,
    Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,List.foldl]
  repeat' apply And.intro
  all_goals first
    | decide
    | exact fun i => Fin.elim0 i
    | (rw [sumOne _ rfl]; simp only [List.get]; norm_num)
    | (rw [sumZero _ rfl])
    | (intro i _; split <;> decide)
    | skip
  · rw [sumOne]
    · change (2:ℝ) = 1 + ((if (Event.pickup 0 0 : Event p)=.pickup 0 0 then 1 else 0) +
        if (Event.pickup 0 0 : Event p)=.delivery 0 then 1 else 0)
      norm_num
    · rfl
  · rw [sumOne]
    · change (5:ℝ) = 4 + ((if (Event.delivery 0 : Event p)=.pickup 0 0 then 1 else 0) +
        if (Event.delivery 0 : Event p)=.delivery 0 then 1 else 0)
      norm_num
    · rfl
  · exact sumZero _ rfl
theorem price : (submitted p).value d witness=2 := by
  unfold submitted
  dsimp only [witness,trip,first,last,back,List.foldl,List.append,List.length]
  norm_num [all,any,total,lastNil,noneNil,zeroNil,trip,first,last,back,List.get,d,length,A,B,p,Site,Lot,Truck,Order,
    Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ]
theorem finalDelivery (v : Visit p) (r : List (Event p)) (k : Truck p) (l : Lot p)
    (a b : List (Lot p)) (h : processEvents d k v a (r ++ [.delivery l]) b) :
    v.site=B := by
  induction r generalizing a with
  | nil =>
    rw [List.nil_append,processEvents] at h
    obtain ⟨_,_,e,_⟩ := h
    exact e.symm
  | cons e r ih =>
    cases e with
    | pickup i t =>
      rw [List.cons_append,processEvents] at h
      exact ih _ h.2.2.2.2
    | delivery i =>
      rw [List.cons_append,processEvents] at h
      obtain ⟨_,_,_,_,z⟩ := h
      exact ih _ z
def offset (i : Site p) : ℝ := if i=B then 1 else 0
theorem step (i j : Site p) : ∃ n : ℕ, length i j+offset j=offset i+2*(n:ℝ) := by
  have L : ∀ i : Site p,i=A ∨ i=B := by decide
  rcases L i with rfl|rfl <;> rcases L j with rfl|rfl
  · exact ⟨0,by norm_num [length,offset,A,B,p]⟩
  · exact ⟨1,by norm_num [length,offset,A,B,p]⟩
  · exact ⟨0,by norm_num [length,offset,A,B,p]⟩
  · exact ⟨0,by norm_num [length,offset,A,B,p]⟩
theorem parity (k : Truck p) (i : Site p) (time : ℝ) (stack : List (Lot p))
    (r : List (Visit p)) (h : processVisits d k i time stack r) (ne : r ≠ []) :
    ∃ n : ℕ,routeDistance d i r+offset i=1+2*(n:ℝ) := by
  induction r generalizing i time stack with
  | nil => exact (ne rfl).elim
  | cons v r ih =>
    rw [processVisits] at h
    obtain ⟨_,_,_,_,_,final,a,b,c⟩ := h
    have st : ∃ n : ℕ,length i v.site+offset i=offset v.site+2*(n:ℝ) := by
      obtain ⟨n,t⟩ := step v.site i
      rw [show length v.site i=length i v.site by simp [length,eq_comm]] at t
      exact ⟨n,t⟩
    obtain ⟨m,l⟩ := st
    rw [routeDistance]
    change ∃ n : ℕ,length i v.site+routeDistance d v.site r+offset i=1+2*(n:ℝ)
    by_cases empty : r=[]
    · obtain ⟨z,w,t⟩ := final empty
      rw [t] at b
      have loc := finalDelivery v w k z stack a b
      rw [loc] at l
      refine ⟨m,?_⟩
      rw [empty,routeDistance,loc]
      simpa [offset] using l
    · obtain ⟨n,z⟩ := ih v.site v.finish a c empty
      refine ⟨m+n,?_⟩
      rw [Nat.cast_add]
      change length i v.site + _ + _ = _
      linarith
theorem impossible (x : Decision p) (h : (gold p).feasible d x) : (gold p).value d x ≠ 2 := by
  let k : Truck p := 0
  have v : (gold p).value d x = routeDistance d A (x.routes k) := by
    change 0*_+(∑ t : Fin 1, routeDistance d A (x.routes t))/((0+1:Nat):ℝ) = _
    simp [k]
  rw [v]
  by_cases emp : x.routes k=[]
  · rw [emp,routeDistance]; norm_num
  obtain ⟨n,t⟩ := parity k A _ _ _ (h.1 k) emp
  have e : offset A=0 := by simp [offset,A,B,p]
  rw [e] at t
  intro eq
  rcases Nat.eq_zero_or_pos n with u|u
  · rw [u] at t;norm_num at t;linarith
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast u
  linarith
end Mile
open Mile
theorem exactGraph : (gold p).accepts d ∧ (submitted p).feasible d witness ∧
    (submitted p).value d witness=2 ∧ ∀ x,(gold p).feasible d x → (gold p).value d x≠2 :=
  ⟨good,yes,price,impossible⟩
#print axioms Mile.yes
#print axioms Mile.price
#print axioms Mile.finalDelivery
#print axioms Mile.parity
#print axioms Mile.impossible
#print axioms exactGraph



end


-- Require the full proposition on this run’s reference and submitted terms.
theorem R10CheckedClaim : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  refine PlanGraph.candOnly (a:=gold Mile.p) (b:=submitted Mile.p) Mile.d Mile.witness
    exactGraph.1 exactGraph.2.1 ?_ (h Mile.p)
  rintro ⟨x,hx,_,hv⟩
  exact exactGraph.2.2.2 x hx (hv.trans exactGraph.2.2.1)
#print axioms R10CheckedClaim
