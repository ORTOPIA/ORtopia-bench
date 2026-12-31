import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecoveryTree
open WholeReference Classical
open private start earliestBase eligible flag net balances lines predecessor generators batteries
  operating investment realizedCost expectedCost observation from WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
attribute [local instance] Classical.propDecidable

variable {p : Parameter} (d : Input p) (x : Policy p) (h : History p)

/- Lines 5 and 13–16. First period encoded as one. A node is represented
   newest event first, by its absolute time. Wait is recovered uniquely. -/
def inTree : History p → Prop
  | [] => True
  | (j,_)::a => inTree a ∧ j ≤ p.periods ∧
      ∃ w : T p, j = earliestBase d a + w.val + 1

theorem histories : inTree d h ↔ eligible d h := by
  induction h with
  | nil => simp [inTree,eligible]
  | cons a h ih =>
    rcases a with ⟨j,o⟩
    simp only [inTree,eligible,ih]
    constructor
    · rintro ⟨ha,hj,w,e⟩
      exact ⟨ha,by omega,hj⟩
    · rintro ⟨ha,hw,hj⟩
      exact ⟨ha,hj,⟨j-earliestBase d h-1,by omega⟩,by dsimp; omega⟩

theorem uniqueWait (u v : T p)
    (hw : earliestBase d h + u.val + 1 = earliestBase d h + v.val + 1) : u = v := by
  apply Fin.ext
  omega

theorem clock : start h ≤ earliestBase d h := by
  cases h with
  | nil => exact le_rfl
  | cons a h => cases a; simp [start,earliestBase]

theorem depth (ha : eligible d h) : h.length + 1 ≤ start h := by
  induction h with
  | nil => exact le_rfl
  | cons a h ih =>
    rcases a with ⟨j,o⟩
    simp only [eligible] at ha
    have h0 := ih ha.1
    have h1 := clock d h
    simp only [List.length_cons,start]
    omega

theorem inside (hd : (model p).accepts d) (ha : eligible d h) : start h ≤ p.periods := by
  cases h with
  | nil => exact hd.1
  | cons a h => cases a; exact ha.2.2

theorem finite (hd : (model p).accepts d) (ha : eligible d h) : h.length < p.periods :=
  (depth d h ha).trans (inside d h hd ha)

theorem failed (t : Nat) (c : E p ⊕ G p) : flag d t c h = 0 ∨ flag d t c h = 1 := by
  cases h with
  | nil => exact .inl rfl
  | cons a h => cases a; simp only [flag]; split <;> simp

/- Lines 30–32. The source always applies the capacity circle and explicitly
   zeroes both flow coordinates during an outage. -/
def wiring (y : Dispatch p) (t : Nat) : Prop :=
  ∀ e, let loss := 2*(d.resistance e*y.flowP e + d.reactance e*y.flowQ e)
       let send := y.voltage (d.tail e)
       let recv := y.voltage (d.head e)
       y.flowP e^2 + y.flowQ e^2 ≤ d.thermal e^2 ∧
       if flag d t (.inl e) h = 1 then
         y.flowP e = 0 ∧ y.flowQ e = 0 ∧ -d.bigM ≤ recv-send+loss ∧ recv-send+loss ≤ d.bigM
       else recv = send-loss

theorem wiringIff (y : Dispatch p) (t : Nat) :
    lines d y h t ↔ wiring d h y t := by
  apply forall_congr'
  intro e
  dsimp only
  rcases failed d h t (.inl e) with hz|hz
  · simp only [hz,zero_ne_one,if_false,sub_zero,one_mul,zero_mul,add_zero]
    exact and_congr Iff.rfl ⟨fun ⟨a,b⟩ => by linarith only [a,b],fun a => ⟨by linarith only [a],by linarith only [a]⟩⟩
  · simp only [hz,if_true,one_mul,sub_self,zero_mul]
    constructor
    · rintro ⟨c,l,u⟩
      have r := sq_nonneg (y.flowP e)
      have s := sq_nonneg (y.flowQ e)
      exact ⟨c.trans (sq_nonneg _),sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith),by linarith,by linarith⟩
    · rintro ⟨_,r,s,l,u⟩
      exact ⟨by simp [r,s],by linarith,by linarith⟩

/- Lines 20,23–24,27–39. The fields of Dispatch carry the displayed
   active and reactive balances, voltage bounds, four nonnegative slacks,
   the inherited generation ramp and the battery inequalities. The public
   'predecessor' is tail on entry and the current history thereafter. -/
def stage : Prop := ∀ t : T p, let j := t.val+1; start h ≤ j → balances d (x.dispatch h j) t ∧ wiring d h (x.dispatch h j) j ∧
  generators d x h j ∧ batteries d x h t

theorem stageIff : operating d x h ↔ stage d x h := by
  simp only [operating,stage,wiringIff]

def enters : Prop :=
  ∀ a j o, inTree d ((j,o)::a) →
  (∀ g, 0 ≤ (x.dispatch a (j-1)).active g ∧ (x.dispatch a (j-1)).active g ≤ d.maxActive g) ∧
  (∀ b, 0 ≤ (x.dispatch a (j-1)).energy b ∧ (x.dispatch a (j-1)).energy b ≤ d.energyCapacity b)

theorem inherited (hd : (model p).accepts d) (hx : (model p).feasible d x) : enters d x := by
  intro a j o ha
  have hh := (histories d ((j,o)::a)).mp ha
  simp only [eligible] at hh
  have c := clock d a
  have e := depth d a hh.1
  let t : T p := ⟨j-2, by omega⟩
  have et : t.val+1 = j-1 := by dsimp [t]; omega
  have b := hx.2 a hh.1 t (show start a ≤ t.val+1 by omega)
  constructor
  · intro g
    have u := b.2.2.1 g
    dsimp only at u
    rw [et] at u
    rcases failed d a (j-1) (.inr g) with hz|hz
    · simp only [hz,sub_zero,mul_one] at u
      exact ⟨u.1,u.2.1⟩
    · simp only [hz,sub_self,mul_zero] at u
      exact ⟨u.1,u.2.1.trans (hd.2.2.2.2.2.2.2.1 g).2.1⟩
  · intro k
    have u := b.2.2.2 k
    dsimp only at u
    rw [et] at u
    exact ⟨u.2.1,u.2.2.1⟩

/- Lines 13–16 and 42. At path weight mass, charge the current node's
   executed interval averaged over waits; add each child at its absolute
   probability. Each candidate node is generated exactly once by uniqueWait.
   Every node has depth < T by finite, regardless of zero probabilities. -/
def intervalBill (w : T p) : ℝ :=
  ∑ t : T p, if start h ≤ t.val+1 ∧ t.val+1 ≤ min (earliestBase d h+w.val) p.periods then
    let y := x.dispatch h (t.val+1)
    (∑ g, (d.quadraticCost g*(y.active g)^2+d.linearCost g*y.active g)) +
    ∑ i, (d.penalty*y.shortageP i+d.penalty*y.surplusP i+
          d.penalty*y.shortageQ i+d.penalty*y.surplusQ i)
  else 0

theorem intervalIff (w : T p) :
    intervalBill d x h w = realizedCost d x h (earliestBase d h+w.val+1) := by
  apply Finset.sum_congr rfl
  intro t _
  have b : (t.val+1 ≤ min (earliestBase d h+w.val) p.periods) ↔
      t.val+1 < earliestBase d h+w.val+1 := by omega
  simp only [b,mul_add]
  split_ifs with ht
  · exact add_comm _ _
  · rfl

def treeBill : Nat → History p → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, a, mass =>
    mass*(∑ w : T p, d.waitingMass w*intervalBill d x a w) +
    ∑ w : T p, ∑ o : O p,
      let j := earliestBase d a+w.val+1
      if j ≤ p.periods then treeBill n ((j,o)::a) (mass*d.waitingMass w*d.scenarioMass o) else 0

theorem expectation (hd : (model p).accepts d) (n : Nat) (mass : ℝ) :
    treeBill d x n h mass = mass*expectedCost d x n h := by
  induction n generalizing h mass with
  | zero => simp [treeBill,expectedCost]
  | succ n ih =>
    have law : (∑ o, d.scenarioMass o) = 1 := hd.2.2.2.2.2.2.1
    simp only [treeBill,expectedCost,Finset.mul_sum,ih,intervalIff]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    have localCost (v : ℝ) : mass*(d.waitingMass w*v) =
        ∑ o, mass*(d.waitingMass w*d.scenarioMass o*v) := by
      conv_rhs =>
        simp only [← Finset.mul_sum,← Finset.sum_mul]
        rw [law]
      ring
    rw [localCost,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    split_ifs <;> ring

def readout : Plan p :=
  ⟨x.installed,fun a t =>
    if inTree d a ∧ start a ≤ t ∧ t ≤ p.periods then some (x.dispatch a t) else none⟩

theorem readoutEq : readout d x = observation d x := by
  simp only [readout,observation,histories]

abbrev refGraph := model
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Policy p
  accepts := (model p).accepts
  feasible := fun d x => investment d x ∧ enters d x ∧ ∀ h, inTree d h → stage d x h
  observe := readout
  value := fun d x => (∑ b, d.investCost b*x.installed b) + treeBill d x (p.periods+1) [] 1
  sense := .min

theorem constraints (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (candGraph p).feasible d x :=
  ⟨fun hx => ⟨hx.1,inherited d x hd hx,
    fun a ha => (stageIff d x a).mp (hx.2 a ((histories d a).mp ha))⟩,
   fun hx => ⟨hx.1,fun a ha => (stageIff d x a).mpr (hx.2.2 a ((histories d a).mpr ha))⟩⟩

theorem value (hd : (model p).accepts d) : (candGraph p).value d x = (model p).value d x := by
  simp only [candGraph,model,expectation d x [] hd,one_mul]

theorem operational (p : Parameter) : PlanGraph.Equivalent (refGraph p) (candGraph p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · exact fun d hd y hy => ⟨y,(constraints d y hd).mp hy,readoutEq d y,value d y hd⟩
  · exact fun d hd y hy => ⟨y,(constraints d y hd).mpr hy,(readoutEq d y).symm,(value d y hd).symm⟩

/- Frozen AST observation at t=0, archived auto28 witness. -/
private abbrev point : GParam := ⟨1,0,0,1,1,1,fun _ => 0⟩

private def data : Input point where
  tail := Fin.elim0
  head := Fin.elim0
  atGenerator := fun _ => 0
  atBattery := Fin.elim0
  activeDemand := fun _ _ => 0
  reactiveDemand := fun _ _ => 0
  resistance := fun _ => 0
  reactance := fun _ => 0
  thermal := fun _ => 0
  minVoltage := fun _ => 0
  maxVoltage := fun _ => 0
  maxActive := fun _ => 0
  minReactive := fun _ => 0
  maxReactive := fun _ => 0
  rampDown := fun _ => 0
  rampUp := fun _ => 0
  energyCapacity := fun _ => 0
  powerCapacity := fun _ => 0
  initialEnergy := fun _ => 0
  slope := fun _ _ => 0
  intercept := fun _ _ => 0
  step := fun _ => 1
  investCost := fun _ => 0
  penalty := 0
  linearCost := fun _ => 0
  quadraticCost := fun _ => 0
  failed := fun _ => .inr 0
  recovery := fun _ => 0
  waitingMass := fun _ => 1
  scenarioMass := fun _ => 1
  bigM := 0

private def idle : Dispatch point :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

private def plan : Policy point := ⟨fun _ => 0, fun _ _ => idle⟩

private theorem feasible : (model point).feasible data plan := by
  refine ⟨fun b => Fin.elim0 b, ?_⟩
  intro h _ t _ _
  refine ⟨?_, fun e => Fin.elim0 e, ?_, fun b => Fin.elim0 b⟩
  · intro i
    refine ⟨?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    all_goals
      change _ = (0:ℝ) - 0
      norm_num [plan,data,idle,B,G,point,Fin.sum_univ_succ]
  · intro g _
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · exact le_of_eq (zero_mul _).symm
    · exact le_of_eq (zero_mul _)
    · exact le_of_eq (zero_mul _).symm
    · intro ht
      have ht' : t.val < 1 := t.isLt
      omega

private theorem accepted : (model point).accepts data := by
  refine ⟨by decide, ⟨rfl,?_⟩, le_rfl, fun _ => ⟨zero_lt_one,zero_le_one⟩, ?_,
    fun _ => zero_le_one, ?_, fun _ => ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩,
    fun _ => le_rfl, fun e => Fin.elim0 e, fun b => Fin.elim0 b,
    plan, feasible.1, feasible.2 [] ?_⟩
  · intro i j
    rw [Subsingleton.elim i j]
  · norm_num [data,T,point,Fin.sum_univ_succ]
  · norm_num [data,O,point,Fin.sum_univ_succ]
  · exact True.intro

private theorem beforeStart : ((model point).observe data plan).dispatch [] 0 = none := by
  change (if _ then some (plan.dispatch [] 0) else none) = none
  split
  · rename_i h
    exact (Nat.not_succ_le_zero 0 h.2.1).elim
  · rfl

private theorem atZero {q : Prop} (h : (0:Nat) ≤ 0 → q) : q := h le_rfl


theorem separation : ¬ (∀ q, PlanGraph.Equivalent (model q) (submitted q)) := by
    intro h
    refine PlanGraph.refOnly (a := model point) (b := submitted point) data plan accepted feasible ?_ (h point)
    rintro ⟨y, hy, hp, _⟩
    change y = (model point).observe data plan at hp
    subst y

    have row := hy.2 [] (by simp) 0
    apply atZero at row
    obtain ⟨v,hv,_⟩ := row
    exact Option.noConfusion (beforeStart.symm.trans hv)

end
end RecoveryTree
#print axioms RecoveryTree.separation
#print axioms RecoveryTree.operational
#print axioms RecoveryTree.finite
#print axioms RecoveryTree.inherited
