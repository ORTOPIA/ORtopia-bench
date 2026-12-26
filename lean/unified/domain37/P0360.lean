
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8500
noncomputable section
open WholeReference Rail Classical
open scoped BigOperators
namespace Domain37

variable {p : GParam}

-- This is a property of the public controls. The reference energy constraint
-- implies it for each feasible plan. No blanket bounds on breakpoints, input
-- noises or unrelated timetables are needed.
def forwardTime (d : Input p) (u : Plan p) : Prop :=
  ∀ (i : SectionIdx) j, 0 ≤ (d.plannedDwell i.castSucc j + u.dwellControl i.castSucc j + d.dwellNoise i.castSucc j) +
    (d.running i j + u.runControl i j + d.runNoise i j)

theorem clock (d : Input p) (x : State p) (t : timetable d x)
    (i : SectionIdx) (j : Train p) :
    x.arrive i.succ j - x.arrive i.castSucc j = dwell d x i.castSucc j + run d x i j := by
  rw [(t.2.1 i j).1, depart]
  ring

theorem necessity (d : Input p) (x : State p) (h : (model p).feasible d x) :
    forwardTime d x.toPlan := by
  intro i j
  have a : 0 ≤ auxiliary x i.succ j := (h.2.2.2 i.succ j).2.2.2.2.2.2.2.2.2
  simp only [auxiliary, Fin.cases_succ] at a
  have positive : 0 < 50 + 0.11 * x.onboard i.castSucc j :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (h.2.1 i.castSucc j).2.2.2.1)
  rw [clock d x h.1] at a
  exact le_of_not_gt fun n => (not_lt.mpr a)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg positive n) (by norm_num))

theorem energyNonnegative (d : Input p) (x : State p) (t : timetable d x) (q : passengers d x)
    (order : forwardTime d x.toPlan) (s : Station) (j : Train p) : 0 ≤ auxiliary x s j := by
  induction s using Fin.cases with
  | zero => simp [auxiliary]
  | succ i =>
    simp only [auxiliary, Fin.cases_succ, clock d x t]
    have passengersNonnegative := (q i.castSucc j).2.2.2.1
    exact div_nonneg (mul_nonneg (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) passengersNonnegative)) (order i j)) (by norm_num)

section
variable (d : GInput p) (x : State p)
theorem physical (w : M p) (bd : x.board=boarding d x) (gg : gears d x) (ok : forwardTime d x.toPlan) :
    (submitted p).feasible d (pack d x w) ↔ (gold p).feasible d x ∧ w=taken d x := by
  dsimp only [submitted,pack]
  have pi (s : Station) (j : Train p) : (∑ i : Station, if i.val + 1 = s.val then x.onboard i j else 0) = incoming x s j :=
    ps (n:=9) (fun i => x.onboard i j) s
  have mb (s : Station) (j : Train p) : max (braking d x s j - (∑ k,x.transfer s j k) / 0.7) 0 =
     max 0 (braking d x s j - sent x s j / 0.7) := max_comm _ _
  have mt (s : Station) (j : Train p) : max (traction d x s j - received x s j) 0 =
     max 0 (traction d x s j - received x s j) := max_comm _ _
  simp only [abs_le,pi,ps,pt,recd,show (7:ℝ)/10=0.7 by norm_num,show (3:ℝ)/100=0.03 by norm_num,
     show (9:ℝ)/10=0.9 by norm_num,show (75:ℝ)/1000=0.075 by norm_num,mb,mt]
  constructor
  · rintro ⟨ar,ad,u,f,n,h,pax,lim,dw,_,_,o,en,st,b⟩
    have t : timetable d x := ⟨f,fun i j => ⟨n i j,(ar i j).1,(ar i j).2,gg i j⟩,
      fun j => u 4 j rfl,fun i j => ⟨(ad i j).1,(ad i j).2,(max_le_iff.mp (dw i j)).1,h i j⟩⟩
    have q : passengers d x := by
      intro i j
      dsimp only
      rw [bd]
      obtain ⟨⟨b1,b2⟩,b3,b4,b5,b6⟩ := lim i j
      exact ⟨rfl,(pax i j).1,(pax i j).2,b1,b2,b5,b3,b4,b6,(max_le_iff.mp (dw i j)).2⟩
    have eq : w=taken d x := funext fun i => funext fun j => (st i j).1
    subst w
    refine ⟨⟨t,q,?_,?_⟩,rfl⟩
    · intro i j k
      have l := o i (opposite i) j k (by simp [opposite];omega)
      rw [← overlapEq];exact l
    · intro i j
      have e := energy d x (fun s k => (b s k).2.2) i j
      exact ⟨(en i j).1.2,(en i j).2.2,(st i j).2,(b i j).2.2.1,(b i j).2.2.2,
        e.2.1,e.2.2,(b i j).2.1.1,(b i j).2.1.2,energyNonnegative d x t q ok i j⟩
  · rintro ⟨⟨t,q,o,en⟩,rfl⟩
    refine ⟨fun i j => ⟨(t.2.1 i j).2.1,(t.2.1 i j).2.2.1⟩,
      fun i j => ⟨(t.2.2.2 i j).1,(t.2.2.2 i j).2.1⟩,?_,t.1,fun i j => (t.2.1 i j).1,
      fun i j => (t.2.2.2 i j).2.2.2,?_,?_,?_,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
    · intro i j e
      have h : i=4 := Fin.ext e
      subst i;exact t.2.2.1 j
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h;exact ⟨h.2.1,h.2.2.1⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      obtain ⟨_,_,_,a,b,c,e,f,g,_⟩ := h
      exact ⟨⟨a,b⟩,e,f,c,g⟩
    · intro i j;have h := q i j;dsimp only at h;rw [bd] at h
      exact max_le (t.2.2.2 i j).2.2.1 h.2.2.2.2.2.2.2.2.2
    · intro i j
      refine ⟨x.level i j,gg i j,?_,rfl,?_,rfl⟩
      · unfold traction outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
      · unfold gain outbound;rw [dif_pos (show i.castSucc.val<9 from i.isLt)];rfl
    · intro i v j k e
      have he := same i v e;subst v
      have h := o i j k;rw [← overlapEq] at h;exact h
    · intro i j
      exact ⟨⟨Finset.sum_nonneg (fun k _ => (o i j k).1),(en i j).1⟩,
        Finset.sum_nonneg (fun k _ => (o (opposite i) k j).1),(en i j).2.1⟩
    · intro i j;exact ⟨rfl,(en i j).2.2.1⟩
    · intro i j
      have z := energy d x (fun s k => ⟨(en s k).2.2.2.1,(en s k).2.2.2.2.1⟩) i j
      obtain ⟨_,_,_,a,b,_,_,c,e,_⟩ := en i j
      exact ⟨z.1,⟨c,e⟩,a,b⟩

end

theorem exactGraph (p : GParam) (d : Input p) (u : Plan p) (cost : ℝ) :
    PlanGraph.Reachable (model p) d u cost ↔
      PlanGraph.Reachable (_root_.submitted p) d u cost ∧ forwardTime d u := by
  constructor
  · rintro ⟨x,h,rfl,rfl⟩
    have b : x.board = boarding d x := funext fun i => funext fun j => (h.2.1 i j).1
    have g : gears d x := fun i j => (h.1.2.1 i j).2.2.2
    have order := necessity d x h
    exact ⟨⟨pack d x (taken d x), (physical d x _ b g order).mpr ⟨h,rfl⟩, rfl, Rail.cost d x⟩, order⟩
  · rintro ⟨⟨y,h,rfl,rfl⟩,order⟩
    obtain ⟨x,w,rfl,b,g⟩ := decomp d y h
    obtain ⟨a,rfl⟩ := (physical d x w b g order).mp h
    exact ⟨x,a,rfl,(Rail.cost d x).symm⟩

-- The actual run on an arc, rather than the sign of any control, suffices.
theorem physicalGraph (p : GParam) (d : Input p) (u : Plan p) (cost : ℝ)
    (runTime : ∀ s j, 0 ≤ d.running s j + u.runControl s j + d.runNoise s j) :
    PlanGraph.Reachable (model p) d u cost ↔
      PlanGraph.Reachable (_root_.submitted p) d u cost := by
  rw [exactGraph]
  refine and_iff_left_of_imp ?_
  rintro ⟨y,h,rfl,rfl⟩
  obtain ⟨x,w,rfl,b,g⟩ := decomp d y h
  intro i j
  have dwellTime : 20 ≤ dwell d x i.castSucc j :=
    (max_le_iff.mp (h.2.2.2.2.2.2.2.2.1 i.castSucc j)).1
  exact add_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 20) dwellTime) (runTime i j)

-- Six trains, all positive planned running times, no disturbances. The first
-- breakpoint covers the full [-30,30] control interval, as in the standard
-- specification. Only the submitted plan travels backward in time.
abbrev fleet : Parameter := ⟨5,fun _ => 1⟩
def origin (s : Station) : ℝ := 999 + 320 * (s.val : ℝ) + if s.val = 0 then 321 else 0
def prior (s : Station) : ℝ := origin s + 20 - if s.val = 0 then 30 else 0
def nominal (s : SectionIdx) : ℝ := if s.val = 0 then 9 else 300
def instance37 : Input fleet where
  running := fun s _ => nominal s
  plannedDwell := fun _ _ => 20
  plannedDepart := fun s j => prior s + 30 + 300 * (j.val : ℝ)
  runNoise := fun _ _ => 0
  dwellNoise := fun _ _ => 0
  rate := fun s j => if s.val = 1 ∧ j.val = 0 then 1200 else 0
  fraction := fun _ _ => 0
  firstArrival := fun j => origin 0 + 300 * (j.val : ℝ)
  preceding := prior
  lower := fun s _ => nominal s - 30
  tractionCoef := fun _ _ => 0
  brakeCoef := fun _ _ => 0
  acceleration := fun _ _ => 0
  deceleration := fun _ _ => 0

def schedule : State fleet where
  runControl := fun i _ => if i.val = 0 then -30 else 0
  dwellControl := fun _ _ => 0
  transfer := fun _ _ _ => 0
  arrive := fun i j => origin i + 300 * (j.val : ℝ)
  onboard := fun _ _ => 0
  left := fun _ _ => 0
  board := fun _ _ => 0
  level := fun _ _ => 0
  energyAfter := fun _ _ => 250

theorem allowed : (model fleet).accepts instance37 := by
  refine ⟨?_, fun s => ⟨Nat.zero_lt_one,?_,fun _ => by norm_num [instance37]⟩⟩
  · intro s j
    simp only [instance37]
    split <;> norm_num
  · intro i j h
    exact False.elim (ne_of_lt h (Subsingleton.elim i j))

theorem coverage :
    (∀ i j, 0 < instance37.running i j ∧ instance37.runNoise i j = 0 ∧
      ∀ u : ℝ, -30 ≤ u → u ≤ 30 → instance37.lower i 0 ≤ instance37.running i j + u) ∧
    (∀ s j, 0 < instance37.plannedDwell s j ∧ instance37.dwellNoise s j = 0) := by
  refine ⟨?_,fun s j => by norm_num [instance37]⟩
  intro i j
  refine ⟨?_,rfl,?_⟩
  · unfold instance37 nominal
    dsimp only
    split <;> norm_num
  · intro u lo _
    change nominal i - 30 ≤ nominal i + u
    linarith

theorem gaps (s : Station) (j : Train fleet) :
    gap instance37 schedule s j =
      if j.val = 0 then (if s.val = 0 then 30 else 0) else 300 := by
  induction j using Fin.cases with
  | zero => simp [gap,previousTrain,depart,dwell,instance37,schedule,prior]
  | succ k =>
    simp [gap,previousTrain,depart,dwell,instance37,schedule]
    ring

theorem dispatch : timetable instance37 schedule := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · intro i j
    refine ⟨?_,?_,?_,?_,fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩
    · simp [run,depart,dwell,instance37,schedule,origin,nominal]
      split <;> ring
    · simp only [schedule]
      split <;> norm_num
    · simp only [schedule]
      split <;> norm_num
    · simp [instance37,run,schedule]
      split <;> linarith
  · intro j
    norm_num [run,instance37,schedule,nominal,show (4:SectionIdx).val=4 from rfl]
  · intro s j
    refine ⟨by norm_num [schedule], by norm_num [schedule], by norm_num [schedule,dwell,instance37],?_⟩
    rw [gaps]
    split_ifs <;> norm_num

theorem emptyQueue (s : Station) (j : Train fleet) : waitingBefore instance37 schedule s j = 0 := by
  have priorZero : previousTrain (schedule.left s) 0 j = 0 := by
    induction j using Fin.cases <;> simp [schedule,previousTrain]
  unfold waitingBefore
  rw [priorZero,gaps]
  by_cases h : s.val = 1 ∧ j.val = 0
  · simp [instance37,h.1,h.2]
  · simp [instance37,h]

theorem flow : passengers instance37 schedule := by
  intro s j
  have c : incoming schedule s j = 0 := by
    induction s using Fin.cases <;> simp [incoming,previousStation,schedule]
  dsimp only
  have off : alight instance37 schedule s j = 0 := by rw [alight,c,mul_zero]
  rw [emptyQueue,off,c]
  norm_num [schedule,dwell,instance37]

theorem energy : weak instance37 schedule := by
  constructor
  · intro i j k
    exact ⟨le_rfl,mul_nonneg (by norm_num) (le_max_left _ _)⟩
  intro i j
  have t : traction instance37 schedule i j = 0 := by
    unfold traction outbound
    split <;> simp [instance37]
  have b : braking instance37 schedule i j = 0 := by
    induction i using Fin.cases <;> simp [braking,inbound,instance37]
  have st : stored schedule i j = 250 := by
    induction j using Fin.cases <;> simp [stored,previousTrain,schedule]
  dsimp only
  unfold taken saved
  rw [b,t,st]
  norm_num [sent,received,schedule]

theorem feasibleSubmission :
    (_root_.submitted fleet).feasible instance37 (pack instance37 schedule (taken instance37 schedule)) := by
  apply packWeak
  · exact funext fun i => funext fun j => (flow i j).1
  · exact fun i j => (dispatch.2.1 i j).2.2.2
  · exact ⟨⟨dispatch,flow,energy⟩,rfl⟩

theorem noReference : ¬ ∃ y, (model fleet).feasible instance37 y := by
  rintro ⟨y,h⟩
  have start : y.arrive 0 0 = 1320 := by
    rw [h.1.1]
    norm_num [instance37,origin]
  have progress := necessity instance37 y h 0 0
  have clockTime : 0 ≤ y.arrive 1 0 - y.arrive 0 0 := by
    rw [show (1:Station) = Fin.succ (0:SectionIdx) from rfl,
      show (0:Station) = Fin.castSucc (0:SectionIdx) from rfl,clock instance37 y h.1]
    exact progress
  have dwellMin := (h.1.2.2.2 1 0).2.2.1
  have dwellMax : dwell instance37 y 1 0 ≤ 35 := by
    have u := (h.1.2.2.2 1 0).2.1
    change 20 + y.dwellControl 1 0 + 0 ≤ 35
    linarith
  have many : 1200 ≤ waitingBefore instance37 y 1 0 := by
    have prev : instance37.preceding 1 = 1339 := by norm_num [instance37,prior,origin,Fin.isValue]
    change 1200 ≤ 1200 * (y.arrive 1 0 + dwell instance37 y 1 0 - instance37.preceding 1) + 0
    linarith
  have firstEmpty : y.onboard 0 0 = 0 := by
    obtain ⟨b,n,_⟩ := h.2.1 0 0
    norm_num [incoming,previousStation,waitingBefore,previousTrain,instance37,alight] at b n
    linarith
  have fromFirst : incoming y 1 0 = 0 := firstEmpty
  have a : alight instance37 y 1 0 = 0 := by simp [alight,fromFirst]
  have board := (h.2.1 1 0).1
  rw [fromFirst,a,sub_zero,add_zero,min_eq_right many] at board
  have service := (h.2.1 1 0).2.2.2.2.2.2.2.2.2
  rw [a,board] at service
  have impossible := le_trans service dwellMax
  norm_num at impossible

theorem separation : (model fleet).accepts instance37 ∧
    (∃ x, (_root_.submitted fleet).feasible instance37 x) ∧
    ¬ ∃ y, (model fleet).feasible instance37 y :=
  ⟨allowed,⟨_,feasibleSubmission⟩,noReference⟩
end Domain37
end
#print axioms Domain37.necessity
#print axioms Domain37.exactGraph
#print axioms Domain37.physicalGraph
#print axioms Domain37.coverage
#print axioms Domain37.separation
