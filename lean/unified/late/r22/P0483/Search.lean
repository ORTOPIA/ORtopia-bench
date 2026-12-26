import Submission
import Mathlib.Tactic.Ring
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section
namespace Search483
abbrev p : Parameter := ⟨1,2,1⟩
def home : Point := (0,0)
def away : Point := (1,0)
def d : Input p where
  initial := fun _ => ⟨home, ∅, []⟩
  clock := 0
  travel := fun _ _ _ pos s _ => |pos.1 - s.position.1| + |pos.2 - s.position.2|
  service := fun _ _ _ _ _ => 1
  moving := fun _ _ _ pos s _ elapsed =>
    let r := elapsed / (|pos.1 - s.position.1| + |pos.2 - s.position.2|)
    (pos.1 + r*(s.position.1-pos.1),pos.2 + r*(s.position.2-pos.2))
  oldCost := fun _ => 0
  alpha := 1
  forecastInterval := 3
  observed := ⟨0,home,away⟩
  forecast := fun _ => ⟨1,away,home⟩
  count := fun _ => 1
def pair (i j : Nat) : Action p := ⟨0,i,j⟩
def x : Plan p := ⟨pair 1 2,fun _ => pair 1 2⟩
theorem dom : domain d := by
  refine ⟨by decide,?_,by norm_num [d],?_,?_,?_,?_,?_⟩
  · change 0 < ∑ h : Fin 1, d.count h
    simp [Fin.sum_univ_one,d]
  · simp [d,legal]
  · intro v z i pos s t
    dsimp [timing,d]
    exact ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),zero_le_one,fun _ => by simp⟩
  · exact fun v w h => False.elim (h (Subsingleton.elim v w))
  · simp [fresh,d]
  · norm_num [fresh,d]
theorem first {a : Action p} (h : admissible d.initial d.observed a) :
    a = pair 1 2 := by
  rcases a with ⟨v,i,j⟩
  obtain ⟨h1,h2,h3,_⟩ := h
  change 1 ≤ i at h1
  change i < j at h2
  change j ≤ 0+2 at h3
  have e : i=1 := by omega
  have f : j=2 := by omega
  rw [e,f,show v = 0 from Subsingleton.elim _ _]
  rfl
def done : Anchor p := ⟨away,∅,[]⟩
def unserved : Anchor p := ⟨away,{0},[⟨0,false,away⟩]⟩
theorem stages : nextFleet false d (pair 1 2) = (fun _ => done) ∧
    nextFleet true d (pair 1 2) = (fun _ => unserved) := by
  constructor <;> funext v <;>
    rw [show v = 0 from Subsingleton.elim _ _] <;>
    norm_num [nextFleet,d,pair,issue,advance,timing,home,away,done,unserved,update]
theorem serve : (model p).feasible d x := by
  change admissible d.initial d.observed (pair 1 2) ∧
    ∀ h, admissible (nextFleet false d (pair 1 2)) (d.forecast h) (pair 1 2)
  rw [stages.1]
  constructor
  · refine ⟨by decide,by decide,by decide,?_⟩
    intro v
    rw [show v = 0 from Subsingleton.elim _ _]
    norm_num [legal,update,issue,d,pair]
  · intro h
    refine ⟨by decide,by decide,by decide,?_⟩
    intro v
    rw [show v = 0 from Subsingleton.elim _ _]
    norm_num [legal,update,issue,d,pair,done]
theorem present : fullCost d d.initial d.observed (pair 1 2) d.clock = 6 := by
  norm_num [fullCost,Fin.sum_univ_one,V,p,d,issue,pair,home,away,price,timing,update]
theorem future : fullCost d (fun _ => done) (d.forecast 0) (pair 1 2) 3 = 6 := by
  norm_num [fullCost,Fin.sum_univ_one,V,p,d,issue,pair,home,away,price,timing,update,done]
theorem trueCost : (model p).value d x = 6 := by
  simp only [model,x,show ∀ g : Branch p → ℝ, (∑ h,g h)=g 0 from Fin.sum_univ_one,show ∀ g : V p → ℝ, (∑ v,g v)=g 0 from Fin.sum_univ_one,stages.1,present]
  change 6 - (0:ℝ) + ((1:Nat):ℝ)/((1:Nat):ℝ) * (fullCost d (fun _ => done) (d.forecast 0) (pair 1 2) (0+3)-6) = 6
  norm_num [future]
theorem nextOptions {a : Action p} (h : admissible (fun _ => unserved) (d.forecast 0) a) :
    a = pair 1 2 ∨ a = pair 1 3 ∨ a = pair 2 3 := by
  rcases a with ⟨v,i,j⟩
  obtain ⟨h1,h2,h3,_⟩ := h
  change 1 ≤ i at h1
  change i < j at h2
  change j ≤ 1+2 at h3
  rw [show v = 0 from Subsingleton.elim _ _]
  simp only [pair,Action.mk.injEq,true_and]
  omega
theorem expensive (a : Action p) (h : admissible (fun _ => unserved) (d.forecast 0) a) :
    9 ≤ fullCost d (fun _ => unserved) (d.forecast 0) a 3 := by
  rcases nextOptions h with rfl|rfl|rfl <;>
    norm_num [fullCost,Fin.sum_univ_one,V,p,d,issue,pair,home,away,price,timing,update,unserved]
theorem strictlyMore (z : Plan p) (h : (submitted p).feasible d z) :
    9 ≤ (submitted p).value d z := by
  have e := first h.1
  have h' := h.2 0
  rw [e,stages.2] at h'
  simp only [submitted,show ∀ g : Branch p → ℝ, (∑ i,g i)=g 0 from Fin.sum_univ_one,show ∀ g : V p → ℝ, (∑ i,g i)=g 0 from Fin.sum_univ_one,e,stages.2]
  change 9 ≤ ((1:Nat):ℝ)/((1:Nat):ℝ)*fullCost d (fun _ => unserved) (d.forecast 0) (z.next 0) (0+3) - 0
  simpa using expensive (z.next 0) h'
def best : Plan p := ⟨pair 1 2,fun _ => pair 2 3⟩
theorem candidateBest : (submitted p).feasible d best ∧ (submitted p).value d best = 9 := by
  constructor
  · refine ⟨serve.1,?_⟩
    intro h
    change admissible (nextFleet true d (pair 1 2)) (d.forecast h) (pair 2 3)
    rw [stages.2]
    refine ⟨by decide,by decide,by decide,?_⟩
    intro v
    rw [show v = 0 from Subsingleton.elim _ _]
    norm_num [legal,update,issue,d,pair,unserved]
  · simp only [submitted,best,show ∀ g : Branch p → ℝ, (∑ i,g i)=g 0 from Fin.sum_univ_one,show ∀ g : V p → ℝ, (∑ i,g i)=g 0 from Fin.sum_univ_one,stages.2]
    norm_num [fullCost,Fin.sum_univ_one,V,p,d,issue,pair,home,away,price,timing,update,unserved]
theorem allRef (z : Plan p) (h : (model p).feasible d z) :
    (model p).value d z = 6 := by
  have e := first h.1
  have hn : z.next = x.next := by
    funext b
    have hh := h.2 b
    rw [e,stages.1] at hh
    rcases eq : z.next b with ⟨v,i,j⟩
    rw [eq] at hh
    obtain ⟨h1,h2,h3,_⟩ := hh
    change 1 ≤ i at h1
    change i < j at h2
    change j ≤ 0+2 at h3
    rw [show i=1 by omega, show j=2 by omega,show v = 0 from Subsingleton.elim _ _]
    rfl
  have hzx : z = x := by
    cases z
    simp only at e hn
    rw [e,hn]
    rfl
  rw [hzx]
  exact trueCost
#print axioms allRef
#print axioms candidateBest
theorem businessFailure :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (∃ y, (model p).feasible d y ∧ (model p).value d y = 6) ∧
    ∀ z, (submitted p).feasible d z → 9 ≤ (submitted p).value d z :=
  ⟨dom,dom,⟨x,serve,trueCost⟩,strictlyMore⟩
theorem failure : ¬PlanGraph.Equivalent (model p) (submitted p) := by
  apply PlanGraph.refOnly (a := model p) (b := submitted p) d x dom serve
  rintro ⟨z,hz,_,hv⟩
  exact (ne_of_gt (lt_of_lt_of_le (by norm_num : (6:ℝ)<9) (strictlyMore z hz))) (hv.trans trueCost)
#print axioms businessFailure
#print axioms failure
end Search483
namespace Fleet483
abbrev p : Parameter := ⟨2,2,1⟩
def home : Point := (0,0)
def away : Point := (1,0)
def d : Input p where
  initial := fun _ => ⟨home, ∅, []⟩
  clock := 0
  travel := fun _ _ _ pos s _ => |pos.1 - s.position.1| + |pos.2 - s.position.2|
  service := fun v _ _ s _ => if v.val=0 then 1 else if s.person.val = 0 then 1/2 else 5/4
  moving := fun _ _ _ pos s _ elapsed =>
    let r := elapsed / (|pos.1 - s.position.1| + |pos.2 - s.position.2|)
    (pos.1 + r*(s.position.1-pos.1),pos.2 + r*(s.position.2-pos.2))
  oldCost := fun _ => 0
  alpha := 1
  forecastInterval := 3
  observed := ⟨0,home,away⟩
  forecast := fun _ => ⟨1,away,home⟩
  count := fun _ => 1
def act (v : V p) : Action p := ⟨v,1,2⟩
def plan (v : V p) : Plan p := ⟨act v,fun _ => act v⟩
theorem dom : domain d := by
  refine ⟨by decide,?_,by norm_num [d],?_,?_,?_,?_,?_⟩
  · change 0 < ∑ h : Fin 1, d.count h
    simp [Fin.sum_univ_one,d]
  · simp [d,legal]
  · intro v z i pos s t
    dsimp [timing,d]
    refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_,fun _ => by simp⟩
    split <;> norm_num
    split <;> norm_num
  · intro v w _ l h
    simp [d] at h
  · simp [fresh,d]
  · norm_num [fresh,d]
theorem first {a : Action p} (h : admissible d.initial d.observed a) :
    a = act a.vehicle := by
  rcases a with ⟨v,i,j⟩
  obtain ⟨h1,h2,h3,_⟩ := h
  change 1 ≤ i at h1
  change i < j at h2
  change j ≤ 0+2 at h3
  rw [show i=1 by omega,show j=2 by omega]
  rfl
def homeState : Anchor p := ⟨home,∅,[]⟩
def done : Anchor p := ⟨away,∅,[]⟩
def pending : Anchor p := ⟨away,{0},[⟨0,false,away⟩]⟩
def state (b : Bool) (i v : V p) : Anchor p :=
  if v=i then if b && i.val==0 then pending else done else homeState
theorem casesV : ∀ v : V p, v=0 ∨ v=1 := by decide
theorem vsum : ∀ g : V p → ℝ, (∑ v,g v) = g 0 + g 1 := Fin.sum_univ_two
theorem stages (b : Bool) (i : V p) : nextFleet b d (act i) = state b i := by
  funext v
  have ev := casesV v
  have ei := casesV i
  rcases ev with rfl|rfl <;> rcases ei with rfl|rfl <;> cases b <;>
    norm_num [nextFleet,d,act,issue,advance,timing,home,away,done,pending,update,state,homeState]
theorem serveFirst (i : V p) : admissible d.initial d.observed (act i) := by
  refine ⟨by simp [act],by simp [act],by simp [act,d],?_⟩
  intro v
  by_cases hv : v=i <;> norm_num [legal,update,issue,d,act,hv]
theorem serveSecond (i : V p) :
    admissible (state false i) (d.forecast 0) (act i) := by
  refine ⟨by simp [act],by simp [act],by simp [act,state,done],?_⟩
  intro v
  by_cases hv : v=i <;> norm_num [legal,update,issue,d,act,hv,state,done,homeState]
theorem refOK : (model p).feasible d (plan 0) := by
  refine ⟨serveFirst 0,?_⟩
  intro h
  simp only [plan,stages]
  exact serveSecond 0
theorem subOK : (submitted p).feasible d (plan 1) := by
  refine ⟨serveFirst 1,?_⟩
  intro h
  simp only [plan,stages]
  have e : state true 1 = state false 1 := by funext v; simp [state]
  rw [e]
  exact serveSecond 1
def amount (b : Bool) (i : V p) (a : Action p) :=
  fullCost d (state b i) (d.forecast 0) a 3
theorem refAmount (z : Plan p) (hz : (model p).feasible d z) :
    (model p).value d z = amount false z.current.vehicle (z.next 0) := by
  simp only [model,show ∀ g : Branch p → ℝ, (∑ i,g i)=g 0 from Fin.sum_univ_one]
  have e := first hz.1
  have cost0 : (∑ v, d.oldCost v) = 0 := by simp [d]
  have e' : nextFleet false d z.current = state false z.current.vehicle :=
    (congrArg (nextFleet false d) e).trans (stages false _)
  rw [cost0,e']
  simp only [show d.count 0 = 1 from rfl, Nat.cast_one,div_one,one_mul,sub_zero,
    show d.clock + d.forecastInterval = 3 by simp [d]]
  unfold amount
  ring
theorem subAmount (z : Plan p) (hz : (submitted p).feasible d z) :
    (submitted p).value d z = amount true z.current.vehicle (z.next 0) := by
  simp only [submitted,show ∀ g : Branch p → ℝ, (∑ i,g i)=g 0 from Fin.sum_univ_one]
  have e := first hz.1
  have cost0 : (∑ v, d.oldCost v) = 0 := by simp [d]
  have e' : nextFleet true d z.current = state true z.current.vehicle :=
    (congrArg (nextFleet true d) e).trans (stages true _)
  rw [cost0,e']
  simp only [show d.count 0 = 1 from rfl, Nat.cast_one,div_one,one_mul,sub_zero,
    show d.clock + d.forecastInterval = 3 by simp [d],amount]
theorem ref6 : (model p).value d (plan 0) = 6 := by
  rw [refAmount _ refOK]
  norm_num [amount,plan,fullCost,vsum,d,issue,act,home,away,price,timing,update,done,state,homeState]
theorem sub7 : (submitted p).value d (plan 1) = 7 := by
  rw [subAmount _ subOK]
  norm_num [amount,plan,fullCost,vsum,d,issue,act,home,away,price,timing,update,done,state,homeState]
theorem bothDrop (a : Action p) (h : admissible (state false 1) (d.forecast 0) a) :
    7 ≤ amount false 1 a := by
  rcases a with ⟨v,i,j⟩
  obtain ⟨h1,h2,h3,_⟩ := h
  change 1 ≤ i at h1
  change i < j at h2
  have ev := casesV v
  rcases ev with rfl|rfl <;> change j ≤ 0+2 at h3 <;>
    rw [show i=1 by omega,show j=2 by omega] <;>
    norm_num [amount,fullCost,vsum,d,issue,act,home,away,price,timing,update,done,state,homeState]
theorem onePending (a : Action p) (h : admissible (state true 0) (d.forecast 0) a) :
    9 ≤ amount true 0 a := by
  rcases a with ⟨v,i,j⟩
  obtain ⟨h1,h2,h3,_⟩ := h
  change 1 ≤ i at h1
  change i < j at h2
  have ev := casesV v
  rcases ev with rfl|rfl
  · change j ≤ 1+2 at h3
    have choices : (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
    rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [amount,fullCost,vsum,d,issue,act,home,away,price,timing,update,done,state,homeState,pending]
  · change j ≤ 0+2 at h3
    rw [show i=1 by omega,show j=2 by omega]
    norm_num [amount,fullCost,vsum,d,issue,act,home,away,price,timing,update,done,state,homeState,pending]
theorem refNoB (z : Plan p) (hz : (model p).feasible d z) (h : z.current.vehicle = 1) :
    7 ≤ (model p).value d z := by
  rw [refAmount _ hz,h]
  have hh := hz.2 0
  have e := first hz.1
  rw [e,h,stages] at hh
  exact bothDrop _ hh
theorem subNoA (z : Plan p) (hz : (submitted p).feasible d z) (h : z.current.vehicle = 0) :
    9 ≤ (submitted p).value d z := by
  rw [subAmount _ hz,h]
  have hh := hz.2 0
  have e := first hz.1
  rw [e,h,stages] at hh
  exact onePending _ hh
theorem vehicleSeparation :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (model p).feasible d (plan 0) ∧ (model p).value d (plan 0) = 6 ∧
    (submitted p).feasible d (plan 1) ∧ (submitted p).value d (plan 1) = 7 ∧
    (∀ z, (model p).feasible d z → z.current.vehicle = 1 → 7 ≤ (model p).value d z) ∧
    (∀ z, (submitted p).feasible d z → z.current.vehicle = 0 → 9 ≤ (submitted p).value d z) :=
  ⟨dom,dom,refOK,ref6,subOK,sub7,refNoB,subNoA⟩
#print axioms vehicleSeparation
end Fleet483
end

noncomputable section
open WholeReference
open scoped BigOperators
namespace Search483.Boundary
variable {q : Parameter}

-- The cut is not a completion time. We only inspect legs that have
-- started before the cut, and never assume the two state maps agree.
def avoids (d : Input q) (v : V q) (z : List (Stop q)) :
    Nat → Point → List (Stop q) → ℝ → ℝ → Prop
  | _,_,[],_,_ => True
  | i,pos,s::rest,start,elapsed =>
    let span := timing d v z i pos s start
    let leg := span.1+span.2
    leg ≠ elapsed ∧ (leg < elapsed →
      avoids d v z (i+1) s.position rest (start+leg) (elapsed-leg))

theorem sameAdvance (d : Input q) (v : V q) (z : List (Stop q))
    (i : Nat) (pos : Point) (board : Finset (Person q)) (todo : List (Stop q))
    (start elapsed : ℝ) (nn : 0 ≤ elapsed)
    (h : avoids d v z i pos todo start elapsed) :
    advance true d v z i pos board todo start elapsed =
      advance false d v z i pos board todo start elapsed := by
  induction todo generalizing i pos board start elapsed with
  | nil => rfl
  | cons s rest ih =>
    let span := timing d v z i pos s start
    let leg := span.1 + span.2
    have ne : leg ≠ elapsed := h.1
    rcases lt_or_gt_of_ne ne with hl|hl
    · have hy := ih (i+1) s.position (update board s) (start+leg) (elapsed-leg)
        (sub_nonneg.mpr hl.le) (h.2 hl)
      simpa only [advance, Bool.false_eq_true, if_false, if_true, span,leg,hl,hl.le] using hy
    · have hn : leg ≠ 0 := ne_of_gt (lt_of_le_of_lt nn hl)
      simp [advance,show ¬ leg < elapsed from not_lt.mpr hl.le,
        show ¬ leg ≤ elapsed from not_le.mpr hl,hn]

def noTie (d : Input q) (x : Action q) :=
  ∀ v, let a := d.initial v
       let z := issue d.initial d.observed x v
       avoids d v z 1 a.position z d.clock d.forecastInterval

theorem normalized (d : Input q) (hd : domain d) :
    (∑ h, (d.count h:ℝ)/(∑ j, (d.count j:ℝ))) = 1 := by
  have h0 : (0:ℝ) < ∑ h, (d.count h:ℝ) := by exact_mod_cast hd.2.1
  rw [← Finset.sum_div,div_self (ne_of_gt h0)]

theorem cancellation (d : Input q) (hd : domain d) (base first : ℝ) (f : Branch q → ℝ) :
    first - base + (∑ h, (d.count h:ℝ)/(∑ j, (d.count j:ℝ)) * (f h-first)) =
      (∑ h, (d.count h:ℝ)/(∑ j, (d.count j:ℝ)) * f h) - base := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,normalized d hd]
  ring

theorem outsideCompletion (d : Input q) (hd : domain d) (a : Plan q)
    (h : noTie d a.current) :
    ((model q).feasible d a ↔ (submitted q).feasible d a) ∧
    (model q).value d a = (submitted q).value d a := by
  have hf : nextFleet true d a.current = nextFleet false d a.current := by
    funext v
    exact sameAdvance d v _ _ _ _ _ _ _ hd.2.2.1 (h v)
  simp only [model,submitted,hf,iff_self,true_and]
  exact cancellation d hd (∑ v, d.oldCost v) _ (fun b =>
    fullCost d (nextFleet false d a.current) (d.forecast b) (a.next b) (d.clock+d.forecastInterval))

#print axioms sameAdvance
#print axioms normalized
#print axioms outsideCompletion
end Search483.Boundary
end

