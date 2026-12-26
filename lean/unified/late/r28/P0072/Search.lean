import Rows
open WholeReference
open private WholeReference.bit WholeReference.trucksUsing WholeReference.mountedCount WholeReference.launchCount WholeReference.arrivals from WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
noncomputable section
namespace Audit72
variable {p : GParam}

/- Reference equations 45–69. The domain on which to evaluate the big-M
   bounds for row 63 retains the selected arcs' time constraints and all
   other constraints, suppressing only the inactive instances of row 63.
   In particular, this auxiliary domain does NOT consult M_ij when X_ij=0.
   The submitted model is imported separately from Submission.lean. -/
def indicatorModel (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i, d.arc i i = false
  feasible := fun d x =>
    (∀ k i j, x.drive k i j = true → d.arc i j = true) ∧
    (∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false) ∧
    (∀ j : I p, (∑ k, WholeReference.arrivals x k (some j)) + (∑ i, WholeReference.bit (x.delivery i j)) = 1) ∧
    (∀ k, (∑ j : I p, WholeReference.bit (x.drive k none (some j))) ≤ 1 ∧ WholeReference.mountedCount x k ≤ (d.mountCap : ℝ)) ∧
    (∀ k (j : V p), WholeReference.arrivals x k j = ∑ i, WholeReference.bit (x.drive k j i)) ∧
    (∀ i j, d.eligible j = true → WholeReference.bit (x.delivery i j) ≤ WholeReference.launchCount x i ∧
      WholeReference.bit (x.delivery i j) ≤ WholeReference.bit (d.energyOK i j)) ∧
    (∀ k i, WholeReference.bit (x.launch k i) ≤ WholeReference.mountedCount x k ∧ WholeReference.bit (x.launch k i) ≤ WholeReference.arrivals x k (some i)) ∧
    (∀ j, d.eligible j = true → (∑ i, WholeReference.bit (x.delivery i j)) = ∑ i, WholeReference.bit (x.sequence i j)) ∧
    (∀ i j, d.eligible j = true →
      (d.eligible i = true → WholeReference.bit (x.sequence i j) + WholeReference.launchCount x i ≤ 1 + WholeReference.bit (x.delivery i j) ∧
        (∀ l, WholeReference.bit (x.delivery l i) - WholeReference.bit (x.delivery l j) ≤ 1 + WholeReference.launchCount x i - WholeReference.bit (x.sequence i j)) ∧
        WholeReference.bit (x.sequence i j) ≤ (∑ l, WholeReference.bit (x.delivery l i)) + WholeReference.launchCount x i) ∧
      (d.eligible i = false → WholeReference.bit (x.sequence i j) ≤ WholeReference.bit (x.delivery i j))) ∧
    (∀ i k, (∑ j, WholeReference.bit (x.sequence i j)) ≤ WholeReference.mountedCount x k + d.mCount * (1 - WholeReference.bit (x.launch k i))) ∧
    (∀ i, (∑ j, WholeReference.bit (x.sequence i j)) ≤ 1 + d.mFanout * WholeReference.launchCount x i) ∧
    (∀ j k, 0 ≤ x.allocated k j ∧ d.demand j + (∑ i, d.demand i * WholeReference.bit (x.delivery j i)) -
      x.allocated k j ≤ d.mLoad j * (1 - WholeReference.arrivals x k (some j))) ∧
    (∀ k, (∑ j, x.allocated k j) + d.droneWeight * WholeReference.mountedCount x k ≤ d.truckCap) ∧
    (∀ j : I p, d.truckTime none (some j) - x.time (some j) ≤ d.mDepart j * (1 - WholeReference.trucksUsing x none (some j))) ∧
    (∀ i j, WholeReference.trucksUsing x (some i) j ≠ 0 → x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j ≤
      d.mDrive i j * (1 - WholeReference.trucksUsing x (some i) j)) ∧
    (∀ i j, d.eligible j = true → x.time (some i) + d.prep + d.flightTime i j - x.time (some j) ≤
      d.mFlight i j * (2 - WholeReference.bit (x.sequence i j) - WholeReference.bit (x.delivery i j)) ∧
      x.time (some j) + d.droneService j + d.flightTime j i - x.time (some i) - x.dwell i ≤
      d.mReturn i j * (1 - WholeReference.bit (x.delivery i j))) ∧
    (∀ l i j, d.eligible i = true → d.eligible j = true →
      x.time (some i) + d.droneService i + d.flightTime i l + d.prep + d.flightTime l j - x.time (some j) ≤
      d.mSequence i j l * (2 - WholeReference.bit (x.sequence i j) - WholeReference.bit (x.delivery l i))) ∧
    (∀ i, 0 ≤ x.dwell i ∧ d.truckService i * (∑ k, WholeReference.arrivals x k (some i)) ≤ x.dwell i) ∧
    (∀ i, 0 ≤ x.time i ∧ x.time i ≤ d.deadline i) ∧ (∀ id, (∑ k, WholeReference.bit (x.mounted k id)) ≤ 1)
  observe := fun _ x => x
  value := fun d x => (∑ i, ∑ j, d.truckTime i j * WholeReference.trucksUsing x i j) + (∑ i, x.dwell i)
  sense := .min


def offSet (d : GInput p) (i : I p) (j : V p) : Set ℝ :=
  {v | ∃ x : Plan p, (indicatorModel p).feasible d x ∧
    WholeReference.trucksUsing x (some i) j = 0 ∧
    v = x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j}

-- Mathematical meaning of "有效松弛上界" (reference, line 18).
-- Only row 63 needs to be examined. All other M constraints stay in place.
def validTime (d : GInput p) : Prop :=
  ∀ i j, d.mDrive i j ∈ upperBounds (offSet d i j)

theorem allowedToIndicator (d : GInput p) (x : GPlan p)
    (h : (submitted p).feasible d x) : (indicatorModel p).feasible d x := by
  dsimp only [submitted] at h
  simp only [bz,bf] at h
  obtain ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩ := h
  have inactive (i j : I p) (e : d.eligible j = false) :
      x.delivery i j = false ∧ x.sequence i j = false :=
    ⟨off i j e,bf.mp (fun w => bf.mpr e (eligible i j w))⟩
  simp only [filterSeq d x inactive,filterQty d x inactive] at seq fan load
  refine ⟨?_,inactive,one,fun k => ⟨out k,mounted k⟩,fun k v => flow v k,energy,fun k i => launch i k,bal,
      fun i j e => ⟨fun h => ⟨pa i j ⟨h,e⟩,fun l => pc l i j ⟨h,e⟩,pd i j ⟨h,e⟩⟩,
      fun h => pb i j ⟨h,e⟩⟩,seq,fan,load,cap,dep,?_,fun i j h => ⟨fly i j h,back i j h⟩,
      fun l i j u v => link l i j ⟨u,v⟩,dwell,clock,equip⟩
  · intro k i j e
    by_contra n
    exact bf.mpr (ar i j k (bf.mp n)) e
  · intro i j moving
    apply drive
    by_contra n
    exact moving (Finset.sum_eq_zero (fun k _ => (bz _).mpr (ar _ _ k (bf.mp n))))

theorem indicatorToPrinted (d : GInput p) (x : GPlan p) (m : validTime d)
    (h : (indicatorModel p).feasible d x) : (gold p).feasible d x := by
  have save := h
  obtain ⟨ar,off,one,out,flow,energy,launch,bal,pair,seq,fan,load,cap,dep,drive,fly,link,dwell,clock,equip⟩ := h
  refine ⟨ar,off,one,out,flow,energy,launch,bal,pair,seq,fan,load,cap,dep,?_,fly,link,dwell,clock,equip⟩
  intro i j
  by_cases e : WholeReference.trucksUsing x (some i) j = 0
  · rw [e,sub_zero,mul_one]
    exact m i j ⟨x,save,e,rfl⟩
  · exact drive i j e

theorem decisionGraph (d : GInput p) (m : validTime d) (x : GPlan p) (r : ℝ) :
    ((gold p).feasible d x ∧ (gold p).value d x = r) ↔
    ((submitted p).feasible d x ∧ (submitted p).value d x = r) := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨((same d x).mp a).1,(cost d x a).symm.trans b⟩
  · rintro ⟨a,b⟩
    have v := indicatorToPrinted d x m (allowedToIndicator d x a)
    exact ⟨v,(cost d x v).trans b⟩

def minimizes (F : GPlan p → Prop) (c : GPlan p → ℝ) (x : GPlan p) :=
  F x ∧ ∀ u, F u → c x ≤ c u
theorem bestSchedules (d : GInput p) (m : validTime d) (x : GPlan p) :
    minimizes ((gold p).feasible d) ((gold p).value d) x ↔
    minimizes ((submitted p).feasible d) ((submitted p).value d) x := by
  constructor
  · rintro ⟨a,lo⟩
    refine ⟨((same d x).mp a).1,?_⟩
    intro u b
    have c := indicatorToPrinted d u m (allowedToIndicator d u b)
    rw [← cost d x a, ← cost d u c]
    exact lo u c
  · rintro ⟨a,lo⟩
    have c := indicatorToPrinted d x m (allowedToIndicator d x a)
    refine ⟨c,?_⟩
    intro u b
    rw [cost d x c,cost d u b]
    exact lo u ((same d u).mp b).1

-- Unconditional diagnostic for EVERY numeric input, including invalid
-- coefficients. Output the specific pair that would have to be under-sized.
theorem exactDifference (d : GInput p) (x : GPlan p) :
    ((submitted p).feasible d x ∧ ¬(gold p).feasible d x) ↔
    ((submitted p).feasible d x ∧ ∃ i j, d.arc (some i) j = false ∧
      d.mDrive i j < x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j) := by
  have zero (h : (submitted p).feasible d x) (i : I p) (j : V p) (a : d.arc (some i) j = false) :
      WholeReference.trucksUsing x (some i) j = 0 := by
    have no := (allowedToIndicator d x h).1
    exact Finset.sum_eq_zero (fun k _ => (bz _).mpr
      (bf.mp (fun r => Bool.noConfusion (a.symm.trans (no k _ _ r)))))
  constructor
  · rintro ⟨h,n⟩
    refine ⟨h,?_⟩
    by_contra hn
    apply n
    apply (same d x).mpr
    refine ⟨h,?_⟩
    intro i j a
    rw [zero h i j a,sub_zero,mul_one]
    exact le_of_not_gt (fun bad => hn ⟨i,j,a,bad⟩)
  · rintro ⟨h,i,j,a,bad⟩
    refine ⟨h,fun g => ?_⟩
    have z := ((same d x).mp g).2 i j a
    rw [zero h i j a,sub_zero,mul_one] at z
    exact bad.not_le z

-- Each actual disagreement furnishes an explicit violation of the
-- deactivation bound on the indicator model (not an input saved by the grader).
theorem witnessInvalid (d : GInput p) (x : GPlan p)
    (h : (submitted p).feasible d x) (n : ¬(gold p).feasible d x) :
    ∃ i j, d.arc (some i) j = false ∧
      ∃ r ∈ offSet d i j, d.mDrive i j < r := by
  obtain ⟨_,i,j,a,bad⟩ := (exactDifference d x).mp ⟨h,n⟩
  have active := allowedToIndicator d x h
  have zero : WholeReference.trucksUsing x (some i) j = 0 :=
    Finset.sum_eq_zero (fun k _ => (bz _).mpr
      (bf.mp (fun r => Bool.noConfusion (a.symm.trans (active.1 k _ _ r)))))
  exact ⟨i,j,a,_,⟨x,active,zero,rfl⟩,bad⟩

namespace Minimized
def trim (x : GPlan p) (H : I p → ℝ) : GPlan p :=
  {x with dwell := fun i => min (x.dwell i) (H i - x.time (some i))}
theorem decrease (x : GPlan p) (H : I p → ℝ) (i : I p) : (trim x H).dwell i ≤ x.dwell i :=
  min_le_left _ _
theorem improves (d : GInput p) (x : GPlan p) (H : I p → ℝ) :
    (submitted p).value d (trim x H) ≤ (submitted p).value d x := by
  dsimp only [submitted,trim]
  exact add_le_add_left (Finset.sum_le_sum (fun i _ => decrease x H i)) _
theorem forced (d : GInput p) (x : GPlan p) (H : I p → ℝ)
    (h : (submitted p).value d x ≤ (submitted p).value d (trim x H)) : trim x H = x := by
  have eq : (trim x H).dwell = x.dwell := by
    funext i
    by_contra ne
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => decrease x H j)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (decrease x H i) ne⟩
    dsimp only [submitted,trim] at h
    exact lt.not_le (le_of_add_le_add_left h)
  exact congrArg (fun f => {x with dwell := f}) eq

def best (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) (d : GInput p) (z : m.Raw d) :=
  m.feasible d z ∧ ∀ y, m.feasible d y → m.value d z ≤ m.value d y
def need (d : GInput p) (x : GPlan p) (i : I p) : Set ℝ := {v | v=0 ∨
   v=d.truckService i*(∑ k,∑ r,if x.drive k r (some i) then (1:ℝ) else 0) ∨
   ∃ j,d.eligible j=true ∧ v=x.time (some j)+d.droneService j+d.flightTime j i-x.time (some i)-
        d.mReturn i j*(1-(if x.delivery i j then (1:ℝ) else 0))}
def dwellLimit (d : GInput p) (x : GPlan p) (i : I p) := sSup (need d x i)
def departure (d : GInput p) (x : GPlan p) (i : I p) := x.time (some i)+dwellLimit d x i
def allowance (d : GInput p) (x : GPlan p) := ∀ i j,d.arc (some i) j=false →
    ∀ v ∈ need d x i, x.time (some i) + v + d.truckTime (some i) j - x.time j ≤ d.mDrive i j
theorem least (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
   ∀ i, IsLUB (need d x i) (dwellLimit d x i) ∧ dwellLimit d x i ≤ x.dwell i := by
  dsimp only [submitted] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dv,bk,_⟩ := h
  intro i
  have e : x.dwell i ∈ upperBounds (need d x i) := by
    rintro y (rfl|rfl|⟨j,u,rfl⟩)
    · exact (dv i).1
    · exact (dv i).2
    · linarith only [bk i j u]
  have hn : (need d x i).Nonempty := ⟨0,Or.inl rfl⟩
  exact ⟨isLUB_csSup hn ⟨_,e⟩,csSup_le hn e⟩
theorem canTrim (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (gold p).feasible d (trim x (departure d x)) ↔ allowance d x := by
  have u := least d x h
  have e (i) : (trim x (departure d x)).dwell i = dwellLimit d x i := by
    simp [trim,departure,min_eq_right (u i).2]
  dsimp only [submitted] at h
  obtain ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩ := h
  have zz (i j) (g : d.arc (some i) j=false) : WholeReference.trucksUsing (trim x (departure d x)) (some i) j = 0 :=
      Finset.sum_eq_zero (fun k _ => ar _ _ k (bf.mpr g))
  rw [same]
  constructor
  · intro hx i j g v hv
    have l := hx.2 i j g
    rw [zz i j g,sub_zero,mul_one,e] at l
    dsimp only [trim] at l
    linarith only [l,(u i).1.1 hv]
  intro q
  constructor
  · refine ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,?_,fly,link,?_,?_,clock⟩
    · intro i j a
      apply le_trans _ (drive i j a)
      exact sub_le_sub_right (add_le_add_right (add_le_add_left (decrease x _ i) _) _) _
    · intro i;rw [e]
      exact ⟨(u i).1.1 (Or.inl rfl),(u i).1.1 (Or.inr (Or.inl rfl))⟩
    · intro i j a
      have q1 := (u i).1.1 (show x.time (some j)+d.droneService j+d.flightTime j i-x.time (some i)-
        d.mReturn i j*(1-(if x.delivery i j then (1:ℝ) else 0)) ∈ need d x i from Or.inr (Or.inr ⟨j,a,rfl⟩))
      rw [e];dsimp only [trim];linarith only [q1]
  · intro i j g
    rw [zz i j g,sub_zero,mul_one,e]
    have b : dwellLimit d x i ≤ d.mDrive i j+x.time j-d.truckTime (some i) j-x.time (some i) := by
      apply (u i).1.2
      intro v hv;linarith only [q i j g v hv]
    dsimp only [trim];linarith
def validSlack (d : GInput p) := ∀ x,(submitted p).feasible d x → allowance d x
theorem exactBounds (d : GInput p) (h : validSlack d) (x : GPlan p) :
    best (gold p) d x ↔ best (submitted p) d x := by
  have step := fun a w => (canTrim d a w).mpr (h a w)
  constructor
  · rintro ⟨a,lo⟩
    refine ⟨((same d x).mp a).1,?_⟩
    intro y b
    have f := step y b
    have u := lo _ f
    rw [cost d x a,cost d _ f] at u
    exact u.trans (improves d y _)
  · rintro ⟨a,lo⟩
    have f := step x a
    have eq := forced d x _ (lo _ ((same d _).mp f).1)
    rw [eq] at f
    refine ⟨f,?_⟩
    intro y g
    rw [cost d x f,cost d y g]
    exact lo y ((same d y).mp g).1

end Minimized

/- A weaker interpretation of line 18 is sufficient for optimization.
   M need only cover the dwelling requirements imposed by the actual
   schedule, even if one can artificially inflate a drone-only stop's
   unused waiting slack forever. Do not demand validity on such excess. -/
def operationalSet (d : GInput p) (i : I p) (j : V p) : Set ℝ :=
  {r | ∃ x : GPlan p, (indicatorModel p).feasible d x ∧
    WholeReference.trucksUsing x (some i) j = 0 ∧
    ∃ v ∈ Minimized.need d x i, r = x.time (some i) + v + d.truckTime (some i) j - x.time j}

def operationalUpper (d : GInput p) : Prop :=
  ∀ i j, d.arc (some i) j = false → d.mDrive i j ∈ upperBounds (operationalSet d i j)

theorem slackAtNeeded (d : GInput p) (m : operationalUpper d) :
    Minimized.validSlack d := by
  intro x h i j a v hv
  have active := allowedToIndicator d x h
  have zero : WholeReference.trucksUsing x (some i) j = 0 :=
    Finset.sum_eq_zero (fun k _ => (bz _).mpr
      (bf.mp (fun r => Bool.noConfusion (a.symm.trans (active.1 k _ _ r)))))
  exact m i j a ⟨x,active,zero,v,hv,rfl⟩

theorem bestUnderOperational (d : GInput p) (m : operationalUpper d) :
    (∀ x, Minimized.best (gold p) d x ↔ Minimized.best (submitted p) d x) ∧
    ∀ r : ℝ, (∃ x, (gold p).feasible d x ∧ (gold p).value d x ≤ r) ↔
      (∃ x, (submitted p).feasible d x ∧ (submitted p).value d x ≤ r) := by
  have h := slackAtNeeded d m
  refine ⟨Minimized.exactBounds d h,fun r => ?_⟩
  constructor
  · rintro ⟨x,fx,le⟩
    rw [cost d x fx] at le
    exact ⟨x,((same d x).mp fx).1,le⟩
  · rintro ⟨x,fx,le⟩
    have g := (Minimized.canTrim d x fx).mpr (h x fx)
    refine ⟨_,g,?_⟩
    rw [cost d _ g]
    exact (Minimized.improves d x _).trans le

end Audit72
end
#print axioms Audit72.allowedToIndicator
#print axioms Audit72.indicatorToPrinted
#print axioms Audit72.decisionGraph
#print axioms Audit72.bestSchedules
#print axioms Audit72.exactDifference
#print axioms Audit72.witnessInvalid
#print axioms Audit72.slackAtNeeded
#print axioms Audit72.bestUnderOperational
