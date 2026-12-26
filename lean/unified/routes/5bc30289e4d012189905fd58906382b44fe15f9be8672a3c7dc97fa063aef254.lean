import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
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
-- import Mathlib.Order.Fin
-- import Mathlib.Algebra.BigOperators.Ring
-- import Mathlib.Data.Fintype.BigOperators
namespace EmptyRemainder
open RenewalMaintenance Finset
abbrev p : Parameter := ⟨1,1,1,1,1,0,0⟩
def d : Input p where
  component := fun _ => ⟨0,by decide⟩
  initial := fun _ => 0
  position := fun _ => 0
  renewed := fun _ => 0
  natural := fun _ => 2
  extra := fun _ => 1
  reference := fun _ => 0
  limit := fun _ => 1
  renewalCost := fun _ => 1
  slow := 1/2
  fast := 1/2
  eta := 1/2
  costScale := 1
  crew := 1
  boundary := fun i => 10*i.val
  traffic := fun _ => 0
  minSlot := 1
  timeGap := 1
  setup := 0
  slotFee := 0
  slotWeight := 1
  trackMin := 0
  trackMax := 1
  minLength := 1
  maxLength := 1
  geometryGap := 1
  onSpeed := 1
  offSpeed := 1
  startTime := 0
  stopTime := 0
  reward := 0
  feedback := 1
def high : Strategic p := fun _ => some ⟨0,by decide⟩
def trial : Trial p := ⟨fun _ => ⟨0,1⟩,fun _ _ => ⟨0,1⟩⟩
def done : Daily p := ⟨high,[trial],univ⟩
theorem accept : (gold p).accepts d := by
  norm_num [gold,WholeReference.model,model,d,p,C,U,Slot,Fin.forall_fin_one,Fin.exists_fin_one]
theorem selected : highOK d d.initial high := by
  norm_num [highOK,high,d,p,C,U,Fin.forall_fin_one,healthy,RenewalMaintenance.cond,avg,Fin.prod_univ_one]
theorem forced {h : Strategic p} (a : highOK d d.initial h) : h=high := by
  let i : C p := ⟨0,by decide⟩
  have t : h=(fun _ => h i) := funext fun j => congrArg h (Subsingleton.elim j i)
  cases k : h i with
  | none =>
    rw [t,k] at a
    norm_num [highOK,high,d,p,C,U,Fin.forall_fin_one,healthy,RenewalMaintenance.cond,avg,Fin.prod_univ_one] at a
  | some z =>
    rw [t,k]
    exact funext fun _ => congrArg some (Subsingleton.elim _ _)
theorem triggered : eligibleSet d high=univ := by ext u; simp [eligibleSet,high]
theorem estimateOK : (greedy d p.units univ).length=1 ∧ estimate d univ=1 := by
  norm_num [estimate,greedy,p,U,d,Cluster,duration,Set.image_univ,Fin.sum_univ_one]
theorem success : trialOK d d.initial univ 1 trial := by
  refine ⟨?_,?_,?_⟩
  · norm_num [midOK,d,lineEnd,p,trial,Slot,Fin.forall_fin_one,Fin.sum_univ_one]
  · intro m _
    simp [midCost,d]
  · intro i _
    refine ⟨?_,?_⟩
    · norm_num [lowOK,d,p,trial,Cluster,duration,Fin.forall_fin_one,Fin.sum_univ_one]
    · intro a _
      simp [lowValue,d]
theorem cleared : remaining d univ trial (p.extraSlots+1) = ∅ := by
  ext u
  simp [remaining,covered,trial,d,lineEnd,p,Slot,Cluster,Fin.exists_fin_one]
-- 'repeat' is scoped only to R ≠ ∅ in the manuscript and in Algorithm 1.
def lawfulSingle (z : Daily p) : Prop :=
  highOK d d.initial z.high ∧ (∀ h, highOK d d.initial h →
    highCost d d.initial z.high ≤ highCost d d.initial h) ∧
  (let us := eligibleSet d z.high
   us ≠ ∅ ∧ (greedy d p.units us).length ≤ p.extraClusters+1 ∧
   ∃ t,z.trials=[t] ∧ trialOK d d.initial us (estimate d us) t ∧
     (let rem := remaining d us t (p.extraSlots+1)
      (rem ≠ ∅ → 0 < (∑ u ∈ us,d.initial u) ∧
        (∑ u ∈ rem,d.initial u)/(∑ u ∈ us,d.initial u) ≤
          d.feedback*((rem.card:ℝ)/us.card*(d.trackMax-d.trackMin)/d.onSpeed)) ∧
      z.treated=us \ rem))
theorem lawful : lawfulSingle done := by
  refine ⟨selected,fun h hh => by rw [forced hh];exact le_rfl,?_⟩
  simp only [done,triggered,estimateOK.1,estimateOK.2]
  refine ⟨univ_nonempty.ne_empty,le_rfl,trial,rfl,success,?_⟩
  rw [cleared];simp
theorem blocked : ¬ ∃ z,(gold p).feasible d z := by
  rintro ⟨z,hz⟩
  change execute d 1 d.initial z at hz
  cases z with
  | nil =>
    rw [execute] at hz
    exact hz ⟨high,selected⟩
  | cons a l =>
    rw [execute] at hz
    have g := hz.2.2.1
    rw [forced hz.1,triggered,if_neg univ_nonempty.ne_empty] at g
    exact g.2.1 (by simp [d])
end EmptyRemainder
namespace EmptyRemainder
theorem r8Issue : (gold p).accepts d ∧ lawfulSingle done ∧ ¬ ∃ z,(gold p).feasible d z :=
  ⟨accept,lawful,blocked⟩
end EmptyRemainder
#print axioms EmptyRemainder.forced
#print axioms EmptyRemainder.estimateOK
#print axioms EmptyRemainder.success
#print axioms EmptyRemainder.cleared
#print axioms EmptyRemainder.lawful
#print axioms EmptyRemainder.blocked
#print axioms EmptyRemainder.r8Issue
-- The alternative comparison below follows the physical algorithm in the
-- supplied problem. It is deliberately separate from the R8 counterexample.
namespace Renewal
open RenewalMaintenance Finset
variable {p : Parameter} {d : Input p}
abbrev Mode (p : Parameter) := C p → Bool
def prob (d : Input p) (b : Bool) := if b then d.fast else d.slow
def mass (d : Input p) (h : Mode p) := ∏ c,prob d (h c)
def chance (d : Input p) (w : Severity p) (a : Strategic p) :=
  ∑ h : Mode p,if ∀ c,healthy d w a c (h c) then mass d h else 0
theorem product (g : C p → Bool → ℝ) :
    (∑ h : Mode p,∏ c,g c (h c)) = ∏ c,(g c false+g c true) := by
  have x := sum_prod_piFinset univ g
  rw [Fintype.piFinset_univ] at x
  rw [x]
  apply prod_congr rfl;intro c _;rw [Fintype.sum_bool,add_comm]
theorem reliability (d : Input p) (w : Severity p) (a : Strategic p) :
    chance d w a = ∏ c,((if healthy d w a c false then d.slow else 0) +
      (if healthy d w a c true then d.fast else 0)) := by
  let g := fun c b => if healthy d w a c b then prob d b else 0
  refine Eq.trans (b:=∑ h : Mode p,∏ c,g c (h c)) ?_ (product g)
  apply sum_congr rfl;intro h _
  split
  · next all =>
    unfold mass
    exact prod_congr rfl fun c _ => (if_pos (all c)).symm
  · next bad =>
    obtain ⟨c,t⟩ := not_forall.mp bad
    exact (prod_eq_zero (f:=fun i => g i (h i)) (mem_univ c) (if_neg t)).symm
theorem normalized (hd : (gold p).accepts d) : d.slow+d.fast=1 := hd.2.2.2.2.1
theorem marginal (hd : (gold p).accepts d) (c : C p) (f : Bool → ℝ) :
    (∑ h : Mode p, mass d h*f (h c)) = d.slow*f false+d.fast*f true := by
  let g := fun i b => prob d b*(if i=c then f b else 1)
  calc
    _ = ∑ h : Mode p,∏ i,g i (h i) := by
      apply sum_congr rfl
      intro h _
      dsimp only [g,mass]
      rw [prod_mul_distrib]
      simp
    _ = ∏ i,(g i false+g i true) := product g
    _ = _ := by
      rw [prod_eq_single c]
      · simp [g,prob]
      · intro i _ hi
        simp [g,prob,hi,normalized hd]
      · simp
def localCost (d : Input p) (w : Severity p) (a : Strategic p) (c : C p) (m : Bool) :=
  (∑ t : Fin p.prediction,|RenewalMaintenance.cond d w a c m (t.val+1)-d.reference c|) +
    if (a c).isSome then d.costScale*d.renewalCost c else 0
def expected (d : Input p) (w : Severity p) (a : Strategic p) :=
  ∑ h : Mode p,mass d h*(∑ c,localCost d w a c (h c))
theorem price (hd : (gold p).accepts d) (w : Severity p) (a : Strategic p) :
    expected d w a = highCost d w a := by
  unfold expected highCost
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [marginal hd c (localCost d w a c)]
  unfold localCost
  rw [mul_add,mul_add,mul_sum,mul_sum,sum_add_distrib]
  have g (b : ℝ) : d.slow*b+d.fast*b=b := by rw [←add_mul,normalized hd,one_mul]
  rw [add_add_add_comm,g]
def riskOK (d : Input p) (w : Severity p) (a : Strategic p) :=
  (∀ t : Fin p.control, (univ.filter (fun c => a c=some t)).card ≤ d.crew) ∧
    d.eta ≤ chance d w a
def top (d : Input p) (w : Severity p) (a : Strategic p) :=
  riskOK d w a ∧ ∀ b,riskOK d w b → expected d w a ≤ expected d w b
theorem strategic (hd : (gold p).accepts d) (w : Severity p) (a : Strategic p) :
    top d w a ↔ highOK d w a ∧ (∀ b,highOK d w b → highCost d w a ≤ highCost d w b) := by
  simp only [top,riskOK,price hd,reliability,highOK]
def clip (d : Input p) (j : Slot p) (z : ℝ) := min (d.boundary j.succ) (max (d.boundary j.castSucc) z)
def fee (d : Input p) (m : Slots p) :=
  (∑ i,∑ j : Slot p,d.traffic j*(clip d j (m i).hi-clip d j (m i).lo))+
    d.slotWeight*d.slotFee*(∑ i, if (m i).hi ≤ lineEnd d then (1:ℝ) else 0)
theorem formula (hd : (gold p).accepts d) (m : Slots p) :
    fee d m = midCost d m := by
  have bounds : ∀ j : Slot p,d.boundary j.castSucc < d.boundary j.succ :=
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hi (j : Slot p) (z : ℝ) :
      clip d j z = max (min (d.boundary j.succ) z) (d.boundary j.castSucc) := by
    unfold clip
    rw [min_max_distrib_left,min_eq_right (bounds j).le,max_comm]
  have lo (j : Slot p) (z : ℝ) :
      clip d j z = min (max (d.boundary j.castSucc) z) (d.boundary j.succ) := min_comm _ _
  unfold fee midCost
  rw [sum_add_distrib,mul_sum]
  refine congrArg₂ (·+·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    (sum_congr rfl fun i _ => ?_)
  · rw [hi,lo]
  · split <;>simp
theorem sorted (hd : (gold p).accepts d) {m : Slots p} {E : ℝ} (h : midOK d E m) :
    StrictMono (fun i => (m i).lo) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have q := h.2.2.2.1 i.castSucc i.succ rfl
  have a : 0<d.minSlot := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have b : 0<d.timeGap := hd.2.2.2.2.2.2.2.2.2.2.2.2.1
  linarith [(h.2.2.1 i.castSucc).1]
def takes (d : Input p) (t : Trial p) (u : U p) (s : Slot p) (i : Cluster p) :=
  (t.slots s).hi ≤ lineEnd d ∧ covered (t.clusters s i) (d.position u)
def leftover (d : Input p) (us : Finset (U p)) (t : Trial p) : ℕ → Finset (U p)
  | 0 => us
  | n+1 => (leftover d us t n).filter (fun u => ¬∃ s i,s.val=n ∧ takes d t u s i)
theorem survivors (d : Input p) (us : Finset (U p)) (t : Trial p) (n : ℕ) :
    leftover d us t n = remaining d us t n := by
  induction n with
  | zero => ext u;simp [leftover,remaining]
  | succ n ih =>
    rw [leftover,ih]
    ext u
    simp only [mem_filter,remaining,takes]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,?_⟩
      rintro ⟨s,i,j,k⟩
      by_cases e : s.val=n
      · exact c ⟨s,i,e,k⟩
      · exact b ⟨s,i,by omega,k⟩
    · rintro ⟨a,b⟩
      refine ⟨⟨a,?_⟩,?_⟩ <;> rintro ⟨s,i,j,k⟩ <;> exact b ⟨s,i,by omega,k⟩
def merit (d : Input p) (w : Severity p) (us : Finset (U p)) (a : Clusters p) :=
  (∑ i,∑ u∈us,w u*(if (a i).lo ≤ d.position u ∧ d.position u ≤ (a i).hi then 1 else 0)) +
  d.reward*(∑ i,(1-(if (a i).hi ≤ d.trackMax then (1:ℝ) else 0)))
theorem merits (d : Input p) (w : Severity p) (us : Finset (U p)) (a : Clusters p) :
    merit d w us a = lowValue d w us a := by
  unfold merit lowValue
  rw [sum_add_distrib,mul_sum]
  refine congrArg₂ (·+·) (sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_)
    (sum_congr rfl fun i _ => ?_)
  · unfold covered;split <;>simp
  · by_cases e : (a i).hi ≤ d.trackMax
    · simp [e,not_lt.mpr e]
    · simp [e,lt_of_not_ge e]
def one (d : Input p) (w : Severity p) (us : Finset (U p)) (E : ℝ) (t : Trial p) :=
  midOK d E t.slots ∧ (∀ m,midOK d E m → fee d t.slots ≤ fee d m) ∧
  StrictMono (fun s => (t.slots s).lo) ∧
  ∀ s,(t.slots s).hi ≤ lineEnd d →
    let T := (t.slots s).hi-(t.slots s).lo
    let eligible := leftover d us t s.val
    lowOK d T (t.clusters s) ∧ ∀ a,lowOK d T a →
      merit d w eligible a ≤ merit d w eligible (t.clusters s)
theorem allocation (hd : (gold p).accepts d) (w : Severity p) (us : Finset (U p)) (E : ℝ) (t : Trial p) :
    one d w us E t ↔ trialOK d w us E t := by
  simp only [one,trialOK,formula hd,merits,survivors]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,sorted hd h.1,h.2.2⟩⟩
-- The denominator is used only in the nonempty branch. This is the
-- operational stopping rule of equations (38)-(39) and Algorithm 1.
def cycle (d : Input p) (w : Severity p) (us : Finset (U p)) :
    ℝ → List (Trial p) → Finset (U p) → Prop
  | _,[],_ => False
  | E,t::ts,z =>
    let R := remaining d us t (p.extraSlots+1)
    let extra := (R.card:ℝ)/us.card*(d.trackMax-d.trackMin)/d.onSpeed
    let W := ∑ u ∈ us,w u
    trialOK d w us E t ∧
    (if R=∅ then ts=[] ∧ z=us else 0<W ∧
      if (∑ u ∈ R,w u)/W > d.feedback*extra then cycle d w us (E+extra) ts z
      else ts=[] ∧ z=us \ R)
def rounds (d : Input p) (w : Severity p) (us : Finset (U p)) :
    ℝ → List (Trial p) → Finset (U p) → Prop
  | _,[],_ => False
  | E,t::ts,z =>
    let R := leftover d us t (p.extraSlots+1)
    let W := ∑ u ∈ us,w u
    let delta := (R.card:ℝ)/us.card*(d.trackMax-d.trackMin)/d.onSpeed
    let test := (∑ u ∈ R,w u)/W - d.feedback*delta
    one d w us E t ∧ (R≠∅ → 0<W) ∧
      ((R≠∅ ∧ test>0 ∧ rounds d w us (E+delta) ts z) ∨
        ((R=∅ ∨ (R≠∅ ∧ test≤0)) ∧ ts=[] ∧ z=us \ R))
theorem feedback (hd : (gold p).accepts d) (w : Severity p) (us : Finset (U p))
    (E : ℝ) (ts : List (Trial p)) (z : Finset (U p)) :
    rounds d w us E ts z ↔ cycle d w us E ts z := by
  induction ts generalizing E with
  | nil => rw [cycle,rounds]
  | cons t ts ih =>
    rw [cycle,rounds]
    simp only [allocation hd,survivors,ih,gt_iff_lt,sub_pos,sub_nonpos]
    by_cases e : remaining d us t (p.extraSlots+1)=∅
    · simp [e]
    · simp only [e,ne_eq,not_false_eq_true,true_implies,true_and,false_or,if_false]
      split
      · next h => simp [h,not_le.mpr h]
      · next h => simp [h,le_of_not_gt h]
-- The submitted options formula spells out the image of a rounding
-- table. Lift the whole vector of component choices, including no action.
structure Clock (p : Parameter) where
  lo : ℝ
  hi : ℝ
  decode : ℝ → Option (Fin p.control)
  options : ∀ a,∃ z,lo ≤ z ∧ z ≤ hi ∧ decode z=a
theorem liftClock (k : Clock p) (a : Strategic p) :
    ∃ t : C p → ℝ,(∀ c,k.lo ≤ t c ∧ t c ≤ k.hi) ∧ (fun c => k.decode (t c))=a := by
  choose t lo hi q using fun c => k.options (a c)
  exact ⟨t,fun c => ⟨lo c,hi c⟩,funext q⟩
theorem clockChoice (k : Clock p) (d : Input p) (w : Severity p) (a : Strategic p) :
    top d w a ↔ ∃ t : C p → ℝ, (∀ c,k.lo ≤ t c ∧ t c ≤ k.hi) ∧
      (fun c => k.decode (t c))=a ∧ riskOK d w a ∧
      ∀ z : C p → ℝ, (∀ c,k.lo ≤ z c ∧ z c ≤ k.hi) →
      riskOK d w (fun c => k.decode (z c)) → expected d w a ≤ expected d w (fun c => k.decode (z c)) := by
  constructor
  · intro h
    obtain ⟨t,b,q⟩ := liftClock k a
    exact ⟨t,b,q,h.1,fun z _ => h.2 _⟩
  · rintro ⟨_,_,_,b,g⟩
    refine ⟨b,fun f hf => ?_⟩
    obtain ⟨t,c,q⟩ := liftClock k f
    have e := g t c
    rw [q] at e
    exact e hf
def trigger (h : Strategic p) := ∃ c,(h c).map Fin.val=some 0
theorem active (hd : (gold p).accepts d) (h : Strategic p) :
    trigger h ↔ eligibleSet d h ≠ ∅ := by
  rw [← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨c,q⟩
    have own : ∀ c, ∃ u, d.component u=c := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨u,l⟩ := own c
    exact ⟨u,renewalAtZero.mpr (by rw [l,q])⟩
  · rintro ⟨u,k⟩
    exact ⟨d.component u,renewalAtZero.mp k⟩
-- An estimate and measurements are external inputs in the paper. They
-- may depend on the planning step (indexed by days remaining). The
-- selected simulation is used only in the absence of new measurements.
structure Environment (p : Parameter) where
  work : Input p → ℕ → Severity p → Finset (U p) → ℝ
  observation : Input p → ℕ → Option (Severity p)
def selected (p : Parameter) : Environment p :=
  ⟨fun d _ _ us => estimate d us,fun _ _ => none⟩
def advance (e : Environment p) (d : Input p) (n : ℕ) (w : Severity p) (a : Daily p) :=
  (e.observation d n).getD (nextSeverity d w a)
-- Operational reference: a full horizon must be executed. No terminal
-- success is awarded to an infeasible high-level subproblem.
def run (e : Environment p) (d : Input p) : ℕ → Severity p → Plan p → Prop
  | 0,_,l => l=[]
  | _+1,_,[] => False
  | n+1,w,a::l =>
    let us := eligibleSet d a.high
    highOK d w a.high ∧ (∀ b,highOK d w b → highCost d w a.high ≤ highCost d w b) ∧
    (if us=∅ then a.trials=[] ∧ a.treated=∅
      else cycle d w us (e.work d (n+1) w us) a.trials a.treated) ∧
    run e d n (advance e d (n+1) w a) l
def plan (e : Environment p) (d : Input p) : ℕ → Severity p → Plan p → Prop
  | 0,_,l => l=[]
  | _+1,_,[] => False
  | n+1,w,a::l =>
    let us := eligibleSet d a.high
    top d w a.high ∧
    (if trigger a.high then rounds d w us (e.work d (n+1) w us) a.trials a.treated
      else a.trials=[] ∧ a.treated=∅) ∧
    plan e d n (advance e d (n+1) w a) l
theorem allDays (hd : (gold p).accepts d) (e : Environment p) (n : ℕ) (w : Severity p) (l : Plan p) :
    plan e d n w l ↔ run e d n w l := by
  induction n generalizing w l with
  | zero => rw [plan,run]
  | succ n ih =>
    cases l with
    | nil => rw [plan,run]
    | cons a l =>
      rw [plan,run]
      simp only [strategic hd,active hd,feedback hd,ih]
      by_cases g : eligibleSet d a.high=∅ <;> simp [g,and_assoc]
def valuesRef (e : Environment p) (d : Input p) : ℕ → Severity p → Plan p → Value
  | _,_,[] => []
  | n,w,a::l =>
    let us := eligibleSet d a.high
    let entries := a.trials.map fun t => (midCost d t.slots, ((List.finRange (p.extraSlots+1)).filter
      (fun s => decide ((t.slots s).hi ≤ lineEnd d))).map fun s => lowValue d w (remaining d us t s.val) (t.clusters s))
    (highCost d w a.high,entries)::valuesRef e d (n-1) (advance e d n w a) l
def scores (e : Environment p) (d : Input p) : ℕ → Severity p → Plan p → Value
  | _,_,[] => []
  | n,w,a::l =>
    let us := eligibleSet d a.high
    let entries := a.trials.map fun t => (fee d t.slots, ((List.finRange (p.extraSlots+1)).filter
      (fun s => decide ((t.slots s).hi ≤ lineEnd d))).map fun s => merit d w (leftover d us t s.val) (t.clusters s))
    (expected d w a.high,entries)::scores e d (n-1) (advance e d n w a) l
theorem allValues (hd : (gold p).accepts d) (e : Environment p) (n : ℕ) (w : Severity p) (l : Plan p) :
    scores e d n w l = valuesRef e d n w l := by
  induction l generalizing w n with
  | nil => rw [scores,valuesRef]
  | cons a l ih =>
    rw [scores,valuesRef]
    simp only [price hd,formula hd,merits,survivors,ih]
theorem selectedValues (d : Input p) (n : ℕ) (w : Severity p) (l : Plan p) :
    valuesRef (selected p) d n w l = values d w l := by
  induction l generalizing w n with
  | nil => rw [values,valuesRef]
  | cons a l ih =>
    rw [values,valuesRef]
    rw [ih]
    rfl
def corrected (p : Parameter) (e : Environment p) : ModelJudge.Model (Input p) (Plan p) Value where
  Raw := fun _ => Plan p
  accepts := (gold p).accepts
  feasible := fun d => run e d p.days d.initial
  observe := fun _ x => x
  value := fun d => valuesRef e d p.days d.initial
  sense := .min
def original (p : Parameter) (e : Environment p) : ModelJudge.Model (Input p) (Plan p) Value where
  Raw := fun _ => Plan p
  accepts := (gold p).accepts
  feasible := fun d => plan e d p.days d.initial
  observe := fun _ x => x
  value := fun d => scores e d p.days d.initial
  sense := .min
end Renewal
namespace EmptyRemainder
open Renewal RenewalMaintenance Finset
theorem allowed : (corrected p (Renewal.selected p)).feasible d [done] := by
  change run (Renewal.selected p) d 1 d.initial [done]
  rw [run]
  refine ⟨EmptyRemainder.selected,fun h q => by rw [forced q]; exact le_rfl,?_,rfl⟩
  simp only [done,triggered,if_neg univ_nonempty.ne_empty,Renewal.selected,estimateOK.2]
  rw [cycle]
  refine ⟨success,?_⟩
  rw [cleared];simp
theorem accepted : (original p (Renewal.selected p)).feasible d [done] :=
  (allDays accept (Renewal.selected p) p.days d.initial [done]).mpr allowed
end EmptyRemainder
open Renewal
theorem effective (p : GParam) (e : Environment p) :
    PlanGraph.Equivalent (corrected p e) (original p e) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(allDays hd e _ _ _).mpr h,rfl,allValues hd e _ _ _⟩
  · intro d hd x h
    exact ⟨x,(allDays hd e _ _ _).mp h,rfl,(allValues hd e _ _ _).symm⟩
end
#print axioms EmptyRemainder.allowed
#print axioms EmptyRemainder.accepted
#print axioms Renewal.reliability
#print axioms Renewal.price
#print axioms Renewal.strategic
#print axioms Renewal.formula
#print axioms Renewal.sorted
#print axioms Renewal.survivors
#print axioms Renewal.merits
#print axioms Renewal.allocation
#print axioms Renewal.feedback
#print axioms Renewal.clockChoice
#print axioms Renewal.active
#print axioms Renewal.allDays
#print axioms Renewal.allValues
#print axioms Renewal.selectedValues
#print axioms effective

#check EmptyRemainder.forced
#check EmptyRemainder.estimateOK
#check EmptyRemainder.success
#check EmptyRemainder.cleared
#check EmptyRemainder.lawful
#check EmptyRemainder.blocked
#check EmptyRemainder.r8Issue
#check EmptyRemainder.allowed
#check EmptyRemainder.accepted
#check Renewal.reliability
#check Renewal.price
#check Renewal.strategic
#check Renewal.formula
#check Renewal.sorted
#check Renewal.survivors
#check Renewal.merits
#check Renewal.allocation
#check Renewal.feedback
#check Renewal.clockChoice
#check Renewal.active
#check Renewal.allDays
#check Renewal.allValues
#check Renewal.selectedValues
#check effective
