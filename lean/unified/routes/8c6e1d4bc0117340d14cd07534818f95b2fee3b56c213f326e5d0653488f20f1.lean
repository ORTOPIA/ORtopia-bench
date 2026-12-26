import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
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
namespace Coincidence
open WholeReference
open scoped BigOperators
abbrev par : GParam := ⟨1,2,1⟩
def d : GInput par := ⟨fun _ => ⟨0,∅,[]⟩,fun _ => 1,fun _ => 2,fun _ => 0,1/4,1,
  ⟨0,1,2⟩,fun _ => ⟨1,0,1⟩,fun _ => 1⟩
def act (i j : Nat) : Action par := ⟨0,i,j⟩
def test (i j : Nat) : GPlan par := ⟨act 1 2,fun _ => act i j⟩

theorem fit (board : Finset (Person par)) (L : List (Stop par)) : fits 2 board L := by
  have enough : ∀ b : Finset (Person par), b.card ≤ 2 := by
    intro b
    simpa [Person,par] using Finset.card_le_univ b
  induction L generalizing board with
  | nil => exact enough _
  | cons s rest ih => exact ⟨enough _,ih _⟩
theorem valid : (gold par).accepts d := by
  change domain d
  refine ⟨by decide,?_,by exact zero_le_one,?_,?_,?_,?_,?_⟩
  · simp [d,par,Fin.sum_univ_one]
  · exact fun _ => ⟨zero_lt_one,rfl,fit _ _⟩
  · simp [d]
  · simp [fresh,d]
  · simp [fresh,d,par]
  · exact fun _ _ => ⟨fun _ => fit _ _,fun _ _ _ _ => fit _ _⟩

/-- At t=1 the vehicle has reached the current pickup. The public reference
    applies it immediately. The original text uses G<t, so the arrival is
    still pending. Three source choices follow, corresponding to the only
    ordered pair of insertion slots among three positions. -/
def atOne : Anchor par := ⟨1,{0},[⟨0,false,2⟩]⟩
theorem advanced (v : V par) : nextFleet d (act 1 2) v = atOne := by
  have h : v = 0 := Subsingleton.elim _ _
  subst v
  norm_num [nextFleet,d,issue,act,advance,update,atOne]

theorem three (a : Action par) (i j : Nat) (v : a.vehicle = 0) (h : a.pickup = i)
    (k : a.delivery = j) : a = act i j := by
  rw [act,← v,← h,← k]
theorem alternatives (x : GPlan par) (hx : (gold par).feasible d x) :
    x = test 1 2 ∨ x = test 1 3 ∨ x = test 2 3 := by
  have cur : x.current = act 1 2 := by
    have h := hx.1
    obtain ⟨a,b,c,_⟩ := h
    change x.current.delivery ≤ 0+2 at c
    have e : x.current.pickup = 1 := by omega
    have f : x.current.delivery = 2 := by omega
    have v : x.current.vehicle = 0 := Subsingleton.elim _ _
    exact three _ _ _ v e f
  have s := hx.2 0
  rw [cur] at s
  obtain ⟨a,b,c,_⟩ := s
  rw [advanced] at c
  change (x.next 0).delivery ≤ 1+2 at c
  have same : ∀ i j, (x.next 0).pickup=i → (x.next 0).delivery=j → x = test i j := by
    intro i j l r
    have next : x.next = fun _ => act i j := by
      funext h
      rw [show h = 0 from Subsingleton.elim _ _]
      exact three _ _ _ (Subsingleton.elim _ _) l r
    exact congrArg₂ Plan.mk cur next
  have tr : ((x.next 0).pickup=1 ∧ (x.next 0).delivery=2) ∨
      ((x.next 0).pickup=1 ∧ (x.next 0).delivery=3) ∨
      ((x.next 0).pickup=2 ∧ (x.next 0).delivery=3) := by omega
  rcases tr with h|h|h
  · exact Or.inl (same _ _ h.1 h.2)
  · exact Or.inr (Or.inl (same _ _ h.1 h.2))
  · exact Or.inr (Or.inr (same _ _ h.1 h.2))

theorem lowerBound (x : GPlan par) (hx : (gold par).feasible d x) : 27/4 ≤ (gold par).value d x := by
  rcases alternatives x hx with rfl|rfl|rfl <;>
    simp only [gold,WholeReference.model,test,issue,advanced] <;>
    norm_num [d,par,Fin.sum_univ_one,act,atOne,issue,price,update,Finset.card_insert_of_not_mem]

theorem optimum : (gold par).feasible d (test 2 3) ∧ (gold par).value d (test 2 3) = 27/4 := by
  simp only [gold,WholeReference.model,test,admissible,issue,advanced]
  norm_num [d,par,Fin.sum_univ_one,act,atOne,legal,price,update,Finset.card_insert_of_not_mem,
    Fin.forall_fin_succ]

def line : List (Stop par) := [⟨0,true,1⟩,⟨0,false,2⟩]
def inserted : List (Stop par) := [⟨1,true,0⟩,⟨1,false,1⟩,⟨0,true,1⟩,⟨0,false,2⟩]
def witness : (submitted par).Raw d := (test 1 2,fun _ => line,fun _ => line,fun _ _ => inserted,
  fun _ => 1,fun _ _ => False,fun _ _ => 23/4)
set_option maxHeartbeats 1800000 in
theorem feasible : (submitted par).feasible d witness := by
  unfold submitted
  norm_num [witness,line,inserted,test,act,d,par,Fin.sum_univ_one,Fin.sum_univ_two,
    Fin.forall_fin_succ,List.foldl_cons]
  have unique : ∀ i : Fin 2, (Finset.univ.filter (fun x => x=i)).card = 1 := by decide
  have nth : ∀ i : Fin 2, ∀ q : DecidablePred (fun x => x = i),
      (@Finset.filter _ (fun x => x=i) q Finset.univ).card = 1 := by
    intro i q
    rw [Subsingleton.elim q (fun a => instDecidableEqFin 2 a i)]
    exact unique i
  norm_num [nth]
theorem better : (submitted par).value d witness = 23/4 := by
  unfold submitted
  norm_num [witness,d,par,Fin.sum_univ_one]
end Coincidence
open Coincidence
theorem serviceFirst : ¬ PlanGraph.Equivalent (gold par) (submitted par) := by
  refine PlanGraph.candOnly d witness valid feasible ?_
  rintro ⟨x,hx,_,e⟩
  have low := lowerBound x hx
  rw [e,better] at low
  norm_num at low

namespace CallFirst
open WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev Board (p : GParam) := Finset (Person p)
abbrev Route (p : GParam) := List (Stop p)
/-- Events in the open interval between requests. If the clock exactly
    matches the latest service time, the incoming request is handled first. -/
def travel (speed : ℝ) : ℝ → Board p → Route p → ℝ → Anchor p
  | pos,b,[],_ => ⟨pos,b,[]⟩
  | pos,b,s::ss,r =>
    let t := |s.position-pos|/speed
    if t < r then travel speed s.position (update b s) ss (r-t)
    else ⟨pos+(s.position-pos)*(r/t),b,s::ss⟩

/-- Submitted absolute departure times, retaining the first departure
    whose clock is not strictly before the next call. -/
def absolute (speed deadline : ℝ) : ℝ → Board p → Route p → ℝ → Anchor p
  | pos,b,[],_ => ⟨pos,b,[]⟩
  | pos,b,s::ss,start =>
    let t := |s.position-pos|/speed
    if start+t < deadline then absolute speed deadline s.position (update b s) ss (start+t)
    else ⟨if t=0 then pos else pos+(s.position-pos)*((deadline-start)/t),b,s::ss⟩

theorem schedule (speed deadline pos : ℝ) (b : Board p) (ss : Route p) (u : ℝ) :
    absolute speed deadline pos b ss u = travel speed pos b ss (deadline-u) := by
  induction ss generalizing pos b u with
  | nil => rfl
  | cons s ss ih =>
    rw [absolute,travel]
    dsimp only
    rw [add_comm u]
    simp only [← lt_sub_iff_add_lt]
    split
    · rw [ih]
      congr 1
      ring
    · split
      · rename_i h
        simp [h]
      · rfl

def clear (speed : ℝ) : ℝ → Route p → ℝ → Prop
  | _,[],_ => True
  | pos,s::ss,r =>
    let t := |s.position-pos|/speed
    t ≠ r ∧ (t < r → clear speed s.position ss (r-t))

theorem noTie (speed pos : ℝ) (b : Board p) (ss : Route p) (r : ℝ) (h : clear speed pos ss r) :
    travel speed pos b ss r = advance speed pos b ss r := by
  induction ss generalizing pos b r with
  | nil => rfl
  | cons s ss ih =>
    rw [clear] at h
    rw [travel,advance]
    dsimp only at h ⊢
    simp only [le_iff_lt_or_eq,or_iff_left h.1]
    split
    · exact ih _ _ _ (h.2 (by assumption))
    · rfl

def charges (alpha speed : ℝ) : ℝ → Board p → Route p → ℝ → List ℝ
  | _,_,[],_ => []
  | pos,b,s::ss,u =>
     let t := |s.position-pos|/speed
     ((1+(b.card:ℝ))*t+alpha*(if s.pickup then 1 else 0)*(u+t))::
       charges alpha speed s.position (update b s) ss (u+t)
theorem invoice (alpha speed pos : ℝ) (b : Board p) (ss : Route p) (u : ℝ) :
    (charges alpha speed pos b ss u).sum = price alpha speed pos b ss u := by
  induction ss generalizing pos b u with
  | nil => rfl
  | cons s ss ih =>
    rw [price,charges,List.sum_cons,ih]
    cases s.pickup <;> simp [add_comm (1:ℝ)]

abbrev Fleet (p : GParam) := V p → Anchor p
def reduced (d : GInput p) (a : Action p) (v : V p) :=
  travel (d.speed v) (d.initial v).position (d.initial v).aboard
    (issue d.initial d.observed a v) d.forecastInterval
def full (d : GInput p) (a : Action p) (v : V p) :=
  absolute (d.speed v) d.forecastInterval (d.initial v).position (d.initial v).aboard
    (issue d.initial d.observed a v) 0
theorem reducedEq (d : GInput p) (a : Action p) : full d a = reduced d a := by
  funext v
  simp only [full,schedule,sub_zero,reduced]
def mass (d : GInput p) (h : Branch p) := (d.count h:ℝ)/(∑ k,(d.count k:ℝ))
theorem normalized {d : GInput p} (hd : domain d) : ∑ h, mass d h = 1 := by
  have pos : 0 < ∑ k,(d.count k:ℝ) := by exact_mod_cast hd.2.1
  unfold mass
  rw [← Finset.sum_div,div_self pos.ne']

def joint (d : GInput p) (F : Fleet p) (c : Call p) (a : Action p) :=
  ∑ v, price d.alpha (d.speed v) (F v).position (F v).aboard (issue F c a v) 0
def expected (d : GInput p) (x : GPlan p) (F : Fleet p) :=
  let value := joint d d.initial d.observed x.current
  value - (∑ v, d.oldCost v) +
    ∑ h, mass d h * (joint d F (d.forecast h) (x.next h) - value)
theorem telescope {d : GInput p} (hd : domain d) (x : GPlan p) (F : Fleet p) :
    expected d x F =
      (∑ h, mass d h * ∑ v, (charges d.alpha (d.speed v) (F v).position
        (F v).aboard (issue F (d.forecast h) (x.next h) v) 0).sum) - ∑ v, d.oldCost v := by
  simp only [expected,invoice,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,normalized hd,one_mul,joint]
  ring

def paper (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := domain
  feasible := fun d a => admissible d.initial d.observed a.current ∧
    ∀ h, admissible (reduced d a.current) (d.forecast h) (a.next h)
  observe := fun _ x => x
  value := fun d x => expected d x (reduced d x.current)
  sense := .min
def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p × Fleet p
  accepts := domain
  feasible := fun d y => y.2 = full d y.1.current ∧ admissible d.initial d.observed y.1.current ∧
    ∀ h, admissible y.2 (d.forecast h) (y.1.next h)
  observe := fun _ y => y.1
  value := fun d y =>
      (∑ h, mass d h * ∑ v, (charges d.alpha (d.speed v) (y.2 v).position
        (y.2 v).aboard (issue y.2 (d.forecast h) (y.1.next h) v) 0).sum) - ∑ v, d.oldCost v
  sense := .min

theorem compatible (p : GParam) : PlanGraph.Equivalent (paper p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨(x,reduced d x.current),⟨(reducedEq _ _).symm,hx⟩,rfl,(telescope hd x _).symm⟩
  · intro d hd y hy
    obtain ⟨x,f⟩ := y
    have e : f = reduced d x.current := hy.1.trans (reducedEq d x.current)
    subst f
    exact ⟨x,hy.2,rfl,telescope hd x _⟩

def regular (p : GParam) :=
  {gold p with accepts := fun d => domain d ∧ ∀ a, admissible d.initial d.observed a → ∀ v, clear (d.speed v) (d.initial v).position (issue d.initial d.observed a v) d.forecastInterval}

theorem sameArchive (p : GParam) : PlanGraph.Equivalent (regular p) (original p) := by
  have eq (d : GInput p) (hd : (regular p).accepts d) (a : Action p) (ha : admissible d.initial d.observed a) :
      full d a = nextFleet d a := by
    rw [reducedEq]
    funext v
    exact noTie _ _ _ _ _ (hd.2 a ha v)
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    refine ⟨(x,nextFleet d x.current),⟨(eq _ hd _ hx.1).symm,hx⟩,rfl,?_⟩
    simp only [original,regular,gold,WholeReference.model,mass,invoice]
  · intro d hd y hy
    obtain ⟨x,f⟩ := y
    have e : f = nextFleet d x.current := hy.1.trans (eq _ hd _ hy.2.1)
    subst f
    refine ⟨x,hy.2,rfl,?_⟩
    simp only [original,regular,gold,WholeReference.model,mass,invoice]
end CallFirst

theorem effective (p : GParam) :
    PlanGraph.Equivalent (CallFirst.paper p) (CallFirst.original p) := CallFirst.compatible p
end
#print axioms serviceFirst
#print axioms CallFirst.schedule
#print axioms CallFirst.noTie
#print axioms CallFirst.invoice
#print axioms CallFirst.telescope
#print axioms CallFirst.sameArchive
#print axioms Coincidence.valid
#print axioms Coincidence.advanced
#print axioms Coincidence.lowerBound
#print axioms Coincidence.optimum
#print axioms Coincidence.feasible
#print axioms Coincidence.better
#print axioms effective

#check serviceFirst
#check CallFirst.schedule
#check CallFirst.noTie
#check CallFirst.invoice
#check CallFirst.telescope
#check CallFirst.sameArchive
#check Coincidence.valid
#check Coincidence.advanced
#check Coincidence.lowerBound
#check Coincidence.optimum
#check Coincidence.feasible
#check Coincidence.better
#check effective
