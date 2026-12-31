/- Distinguish a zero injection at one date from a junction whose prescribed
   injections vanish over the *entire* horizon. The two equalities about
   direction counts are the only constraints controlled by this switch. -/
namespace JunctionMode
open ZeroPeriod
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 4600
variable {p : Parameter}
def pureNode (d : Input p) (i : Node p) := ∀ t, d.demand i t = 0
def nodes (trigger : Prop) (d : Input p) (x : Decision p) (i : Node p) : Prop :=
  (∀ t, box (d.loHead i t) (x.head i t) (d.hiHead i t) ∧ (d.node i = .reservoir → x.head i t = d.prescribed i t)) ∧
  (d.node i = .tank → volume d x.toPlan i 0 = d.initialVolume i ∧ d.initialVolume i ≤ volume d x.toPlan i (Fin.last _)) ∧
  ∀ t, let z := nodeFlow d x.toPlan i t
       let outD := (Finset.univ.filter fun e => d.source e = i).card
       let inD := (Finset.univ.filter fun e => d.dest e = i).card
       let outY := ∑ e, if d.source e = i then bit (x.direction e t) else 0
       let inY := ∑ e, if d.dest e = i then bit (x.direction e t) else 0
       (d.node i = .tank → box (d.minTankFlow i t) z (d.maxTankFlow i t) ∧
         volume d x.toPlan i t.succ = volume d x.toPlan i t.castSucc-d.duration t*z) ∧
       (d.node i = .reservoir → 0 ≤ z ∧ 1 ≤ outY) ∧
       (d.node i = .demand → z = d.demand i t ∧ (0 < z → 1 ≤ outY) ∧ (z < 0 → 1 ≤ inY+(outD:ℝ)-outY) ∧
         (trigger → z = 0 → outD=1 → inD=1 → inY-outY=0) ∧
         (trigger → z = 0 → ((outD=2 ∧ inD=0) ∨ (outD=0 ∧ inD=2)) → inY+outY=1))
def expanded (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  {model p with feasible := fun d x => (∀ i, nodes (pureNode d i) d x i) ∧
    (∀ e t, localArc d x e t) ∧ (∀ e, d.link e = .pump → pumpTime d x e) ∧
    ∀ e t s, (d.link e = .pipe ∨ (d.link e = .pump ∧ s=true)) → envelope d x e t s}
def stable (d : Input p) := ∀ i, d.node i = .demand → ∀ t, d.demand i t = 0 → pureNode d i

theorem relax {d : Input p} {x : Decision p} (h : (model p).feasible d x) :
    (expanded p).feasible d x := by
  refine ⟨fun i => ⟨(h.1 i).1,(h.1 i).2.1,fun t => ?_⟩,h.2⟩
  obtain ⟨a,b,c⟩ := (h.1 i).2.2 t
  refine ⟨a,b,fun hd => ?_⟩
  obtain ⟨g,u,v,s,r⟩ := c hd
  exact ⟨g,u,v,fun _ => s,fun _ => r⟩
theorem restrict {d : Input p} (law : stable d) {x : Decision p}
    (h : (expanded p).feasible d x) : (model p).feasible d x := by
  refine ⟨fun i => ⟨(h.1 i).1,(h.1 i).2.1,fun t => ?_⟩,h.2⟩
  obtain ⟨a,b,c⟩ := (h.1 i).2.2 t
  refine ⟨a,b,fun hd => ?_⟩
  obtain ⟨g,u,v,s,r⟩ := c hd
  exact ⟨g,u,v,fun hz => s (law i hd t (g.symm.trans hz)) hz,
    fun hz => r (law i hd t (g.symm.trans hz)) hz⟩
theorem restriction {d : Input p} (law : stable d) (x : Plan p) (v : ℝ) :
    ((expanded p).accepts d ↔ (model p).accepts d) ∧
    (Reachable (expanded p) d x v ↔ Reachable (model p) d x v) :=
  ⟨Iff.rfl,fun ⟨a,h,e,f⟩ => ⟨a,restrict law h,e,f⟩,
    fun ⟨a,h,e,f⟩ => ⟨a,relax h,e,f⟩⟩

def liftPlan : Decision q := ⟨ship,fun _ _ => true,fun _ _ => false,fun _ _ => false,
    fun _ _ _ => 0,fun _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ _ => false⟩
theorem dispatch : (expanded q).feasible datum liftPlan := by
  have mixed (i : Node q) : ¬ pureNode datum i := by
    intro h
    have u := h 1
    norm_num [datum] at u
    split_ifs at u <;> norm_num at u
  dsimp only [expanded,model]
  simp only [nodes,mixed,false_implies,true_and,and_true]
  norm_num [datum,q,liftPlan,ship,nodeFlow,box,localArc,dirFlag,dirFlow,bit,Node,Link,Time,Date,
    Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff,Fin.val_succ,Bool.forall_bool]
  all_goals decide
theorem distinguishes : (expanded q).accepts datum ∧
    Reachable (expanded q) datum ship 0 ∧
    Reachable (submitted q) datum ship 0 ∧
    ∀ v, ¬ Reachable (model q) datum ship v := by
  refine ⟨legalData,⟨liftPlan,dispatch,rfl,?_⟩,⟨candidate,submittedPlan,rfl,?_⟩,?_⟩
  · dsimp only [expanded,model,datum]
    norm_num
  · dsimp only [submitted,candidate,datum,ship]
    norm_num [q,Time,Link,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro _ ⟨y,hy,hp,_⟩
    exact impossible y hp hy
end
end JunctionMode
#print axioms JunctionMode.relax
#print axioms JunctionMode.restrict
#print axioms JunctionMode.restriction
#print axioms JunctionMode.dispatch
#print axioms JunctionMode.distinguishes

/- Check the remaining time convention separately. Both directions of
   the graph comparison retain the actual end heads in the plan. -/
namespace ArcDates
open ZeroPeriod JunctionMode
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 4500
variable {p : Parameter}

/-- Evaluate the public arc laws at a specified head observation date.
    Rate, volume and operating decisions keep their original period. -/
def localAt (d : Input p) (x : Decision p) (e : Link p) (t : Time p) (k : Date p) :=
  localArc {d with loHead := fun i _ => d.loHead i k, hiHead := fun i _ => d.hiHead i k}
    {x with head := fun i _ => x.head i k} e t

def indexed (p : Parameter) (k : Time p → Date p) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  {model p with feasible := fun d x => (∀ i, nodes (pureNode d i) d x i) ∧
    (∀ e t, localAt d x e t (k t)) ∧ (∀ e, d.link e = .pump → pumpTime d x e) ∧
    ∀ e t s, (d.link e = .pipe ∨ (d.link e = .pump ∧ s=true)) → envelope d x e t s}

theorem restriction (d : Input p) (x : Plan p) (v : ℝ) :
    Reachable (indexed p Fin.castSucc) d x v ↔ Reachable (expanded p) d x v := Iff.rfl

def finalHead : Plan q := {ship with
  head := fun i t => if t.val = 2 ∧ i.val = 0 then 2 else 1}
def choose : Decision q := {liftPlan with toPlan := finalHead}

theorem startAccepted : (expanded q).feasible datum choose := by
  have mixed (i : Node q) : ¬ pureNode datum i := by
    intro h
    have u := h 1
    norm_num [datum] at u
    split_ifs at u <;> norm_num at u
  refine ⟨?_,?_,dispatch.2.2⟩
  · simp only [nodes,mixed,false_implies,true_and,and_true]
    norm_num [datum,q,choose,finalHead,liftPlan,ship,nodeFlow,box,bit,Node,Link,Time,Date,
      Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff,Fin.val_succ]
    all_goals decide
  · norm_num [datum,q,choose,finalHead,liftPlan,ship,box,localArc,dirFlag,dirFlow,bit,Node,Link,Time,Date,
      Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff,Fin.val_succ,Bool.forall_bool]

theorem rejected (x : (submitted q).Raw datum) (hx : (submitted q).feasible datum x)
    (hp : (submitted q).observe datum x = finalHead) : False := by
  have h := hx.2.2.2.2.1 0 1
  change x.1 = finalHead at hp
  cases status : (x.2 0 1).1.1.2 <;>
    norm_num [datum,hp,finalHead,ship,status,q,Fin.val_succ] at h

theorem endRejected (v : ℝ) : ¬ Reachable (indexed q Fin.succ) datum finalHead v := by
  rintro ⟨x,hx,hp,_⟩
  change x.toPlan = finalHead at hp
  have h := ((hx.2.1 0 1).2.1 rfl).2
  norm_num [localAt,hp,datum,finalHead,ship,box,bit,Fin.val_succ] at h

theorem strictDifference :
    Reachable (expanded q) datum finalHead 0 ∧
    (∀ v, ¬ Reachable (submitted q) datum finalHead v) ∧
    ¬ Equivalent (expanded q) (submitted q) := by
  have a : Reachable (expanded q) datum finalHead 0 := by
    refine ⟨_,startAccepted,rfl,?_⟩
    dsimp only [expanded,model,datum]
    norm_num
  have b : ∀ v, ¬ Reachable (submitted q) datum finalHead v := by
    rintro _ ⟨x,hx,hp,_⟩
    exact rejected x hx hp
  exact ⟨a,b,fun h => b 0 ((h.2 datum legalData finalHead 0).mp a)⟩

/-- Switching the arc clock alone still leaves valve opening stored
    privately in the frozen AST while the public plan reads running. -/
def unusedRun : Plan q := {ship with running := fun _ _ => false}
def implicitValve : (submitted q).Raw datum := ⟨unusedRun,candidate.2⟩
theorem endIssue :
    Reachable (submitted q) datum unusedRun 0 ∧
    (∀ v, ¬ Reachable (indexed q Fin.succ) datum unusedRun v) ∧
    ¬ Equivalent (indexed q Fin.succ) (submitted q) := by
  have a : Reachable (submitted q) datum unusedRun 0 := by
    refine ⟨implicitValve,?_,rfl,?_⟩
    · dsimp only [submitted,datum,implicitValve,candidate,unusedRun,ship,q]
      norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.ext_iff]
      decide
    · dsimp only [submitted,datum]
      norm_num
  have b : ∀ v, ¬ Reachable (indexed q Fin.succ) datum unusedRun v := by
    rintro _ ⟨x,hx,hp,_⟩
    change x.toPlan = unusedRun at hp
    have h := ((hx.2.1 0 1).2.1 rfl).1
    norm_num [localAt,hp,datum,unusedRun,ship,box,bit,Fin.val_succ] at h
  exact ⟨a,b,fun h => b 0 ((h.2 datum legalData unusedRun 0).mpr a)⟩

theorem sameBill (d : Input p) (x : Decision p) (y : (submitted p).Raw d)
    (hp : x.toPlan = y.1) : (expanded p).value d x = (submitted p).value d y := by
  dsimp only [expanded,model,submitted]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases pump : d.link e = .pump
  · simp only [if_pos pump,bit,hp]
  · simp [pump]
end
end ArcDates
#print axioms ArcDates.restriction
#print axioms ArcDates.startAccepted
#print axioms ArcDates.rejected
#print axioms ArcDates.endRejected
#print axioms ArcDates.strictDifference
#print axioms ArcDates.endIssue
#print axioms ArcDates.sameBill
