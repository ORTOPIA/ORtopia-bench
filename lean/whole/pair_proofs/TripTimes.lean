import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace TripTimes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


def sameTime (d : Input p) : Prop :=
  ∀ a : Link p, d.endTrip a.val.1 = d.beginTrip a.val.1
abbrev Bands (p : Parameter) := Fin p.bands → ℝ × Bool
abbrev Extra (p : Parameter) := (Trip p → Bool × Bands p × Bands p) ×
  (Link p → Bands p × Bands p)
abbrev Repr (p : Parameter) := Plan p × (Depot p → TypeId p → Extra p)
def band (b : Bands p) : BandUse p := ⟨fun i => (b i).1,fun i => (b i).2⟩
def flatten (b : BandUse p) : Bands p := fun i => (b.amount i,b.enabled i)
def unpack (r : Repr p) : Decision p :=
  fun w k => ⟨r.1 w k,fun i => band ((r.2 w k).1 i).2.1,fun i => band ((r.2 w k).1 i).2.2,
    fun a => band ((r.2 w k).2 a).1,fun a => band ((r.2 w k).2 a).2⟩
def pack (y : Decision p) : Repr p :=
  (fun w k => (y w k).toOperations, fun w k =>
    ((fun i => (decide (incoming (y w k) i = 1),flatten ((y w k).serviceBand i),flatten ((y w k).startBand i))),
      fun a => (flatten ((y w k).chargeBand a),flatten ((y w k).deadBand a))))
theorem recover (y : Decision p) : unpack (pack y) = y := rfl
theorem mark (b : Bool) : (if b then (1:ℝ) else 0) = bit b := rfl
theorem nEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem nLe (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem indicator (P : Prop) [Decidable P] :
    ((↑(if P then 1 else 0 : Nat)) : ℝ) = if P then 1 else 0 := by split <;> simp
theorem combo (P : Prop) [Decidable P] (b : Bool) :
    (if P ∧ b = true then (1:ℝ) else 0) = if P then bit b else 0 := by
  by_cases h : P <;> simp [bit,h]
theorem joint (v b : Bool) :
    (∀ z, some b = some z → bit v ≤ bit z) ↔ (v = true → b = true) := by
  cases b <;> cases v <;> norm_num [bit]
theorem openBand (v : Bool) :
    (∀ z, none = some z → bit v ≤ bit z) ↔ (v = true → true = true) := by simp
theorem balance (v z r t b e m : ℝ) (h : z = r*t) :
    (-m ≤ v-b-z+e ∧ v-b-z+e ≤ m) ↔
      |v-b-r*t+e| ≤ m ∧ |z-v+b-e| ≤ m := by
  rw [← h,show z-v+b-e = -(v-b-z+e) from by ring,abs_neg,and_self,abs_le]
theorem flag (d : Input p) (y : Decision p) (hy : feasible d y)
    (w : Depot p) (k : TypeId p) (i : Trip p) :
    bit (decide (incoming (y w k) i = 1)) = incoming (y w k) i := by
  let cnt := fun (w : Depot p) (k : TypeId p) =>
    (if (y w k).first i then 1 else 0 : Nat) +
      ∑ a : Link p, if a.val.2 = i ∧ (y w k).follow a then 1 else 0
  have e (u : Depot p) (v : TypeId p) : (cnt u v : ℝ) = incoming (y u v) i := by
    simp only [cnt,Nat.cast_add,Nat.cast_sum,indicator,combo,mark,incoming]
  have h : ∑ u, ∑ v, cnt u v = 1 := by
    rw [nEq]
    simp only [Nat.cast_sum,Nat.cast_one,e]
    exact hy.1 i
  have bound : cnt w k ≤ 1 := by
    rw [← h]
    exact le_trans (Finset.single_le_sum (f := cnt w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      (Finset.single_le_sum (f := fun u => ∑ v, cnt u v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
  rw [←e w k]
  rcases (show cnt w k = 0 ∨ cnt w k = 1 by omega) with h|h <;> norm_num [h,bit]

theorem cost (d : Input p) (r : Repr p) :
    (submitted p).value d r = (model p).value d (unpack r) := by
  dsimp only [submitted,model,unpack,bandCost,band]
  simp only [mark,Depot,TypeId,Trip,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k w => ∑ i, d.fixed k * bit ((r.1 w k).first i))]
  simp only [Depot,TypeId,Trip]
  ring

def recorded (r : Repr p) : Prop :=
  ∀ w k i, bit (((r.2 w k).1 i).1) = incoming (unpack r w k) i

theorem exactModel (d : Input p) (agree : sameTime d) (r : Repr p) :
    (submitted p).feasible d r ↔ recorded r ∧ feasible d (unpack r) := by
  dsimp only [submitted]
  simp only [nEq,nLe,Nat.cast_sum,Nat.cast_one,Nat.cast_add,indicator,combo,mark,joint,openBand]
  constructor
  · rintro ⟨use,uniq,counts,bans,energy,start,charge,terms,bands⟩
    refine ⟨fun w k i => (use w k i).1,uniq,?_⟩
    intro w k
    refine ⟨(counts w k).1,(counts w k).2,?_,?_⟩
    · intro i
      rcases energy w k i with ⟨a,b,c,e,f⟩
      rw [(use w k i).2] at f
      have g := ((bands w k).1 i).2
      rw [mul_comm (d.startEnergy w k i)] at g
      have q := ((bands w k).1 i).1
      exact ⟨a,b,c,e,((use w k i).1.symm.trans (use w k i).2),f,abs_le.mpr (start w k i),
        ⟨q.1,fun l => ⟨(q.2 l).1,(q.2 l).2.1,(q.2 l).2.2.1,(q.2 l).2.2.2.1,fun _ => rfl⟩⟩,g⟩
    · intro a
      rcases charge w k a with ⟨time,eq,nn,cap,dur⟩
      rcases terms w k a with ⟨lo,hi,pay,u,l⟩
      have h := (balance _ _ _ _ _ _ _ eq).mp ⟨lo,hi⟩
      have z := ((bands w k).2 a).2
      rw [mul_comm (d.deadEnergy k a)] at h z
      dsimp only [linkOk,unpack]
      rw [agree a]
      exact ⟨bans w k a,time,dur,nn,eq,cap,h.1,h.2,pay,u,l,((bands w k).2 a).1,z⟩
  · rintro ⟨use,uniq,c⟩
    refine ⟨?_,uniq,fun w k => ⟨(c w k).1,(c w k).2.1⟩,?_,?_,?_,?_,?_,?_⟩
    · intro w k i
      have h := (c w k).2.2.1 i
      exact ⟨use w k i,(use w k i).trans h.2.2.2.2.1⟩
    · exact fun w k a => ((c w k).2.2.2 a).1
    · intro w k i
      rcases (c w k).2.2.1 i with ⟨a,b,e,f,h,eq,_⟩
      rw [←h,←use] at eq
      exact ⟨a,b,e,f,eq⟩
    · intro w k i
      exact abs_le.mp ((c w k).2.2.1 i).2.2.2.2.2.2.1
    · intro w k a
      rcases (c w k).2.2.2 a with ⟨_,t,dur,nn,eq,cap,_⟩
      rw [agree a] at t
      exact ⟨t,eq,nn,cap,dur⟩
    · intro w k a
      rcases (c w k).2.2.2 a with ⟨_,_,_,_,eq,_,h,_,nn,u,l,_⟩
      rw [←eq,mul_comm (bit _)] at h
      exact ⟨(abs_le.mp h).1,(abs_le.mp h).2,nn,u,l⟩
    · intro w k
      constructor
      · intro i
        rcases ((c w k).2.2.1 i).2.2.2.2.2.2.2 with ⟨a,b⟩
        rw [mul_comm (d.startEnergy w k i)]
        exact ⟨⟨a.1,fun l => ⟨(a.2 l).1,(a.2 l).2.1,(a.2 l).2.2.1,(a.2 l).2.2.2.1,fun _ e => e.elim⟩⟩,b⟩
      · intro l
        rcases ((c w k).2.2.2 l).2.2.2.2.2.2.2.2.2.2.2 with ⟨a,b⟩
        rw [mul_comm (d.deadEnergy k l) (bit _)]
        exact ⟨a,b⟩
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ sameTime d}
abbrev candGraph (p : Parameter) := submitted p

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok y hy
    exact ⟨pack y,(exactModel d ok.2 _).mpr ⟨flag d y hy,hy⟩,rfl,cost d (pack y)⟩
  · intro d ok r hr
    exact ⟨unpack r,((exactModel d ok.2 r).mp hr).2,rfl,(cost d r).symm⟩

theorem pointwise (d : Input p) (ok : (model p).accepts d) (agree : sameTime d)
    (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,agree⟩ x v

-- Distinct departure and arrival times make a difference even when the
-- connection is unused: the finite inactive time allowance is still checked.
abbrev sample : Parameter := ⟨1,1,2,1⟩
def sampleD : Input sample := ⟨fun _ _ => 2,fun _ => 1,fun _ => 0,fun _ => 1,fun _ _ _ => 0,
  fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => false,
  fun i => i.val + 1,fun i => i.val + 4,1,1,1,1,
  fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,1⟩
def sampleY : Decision sample := fun _ _ =>
  ⟨⟨fun _ => true,fun _ => true,fun _ => false,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0⟩,
    fun _ => ⟨fun _ => 0,fun _ => false⟩,fun _ => ⟨fun _ => 0,fun _ => false⟩,
    fun _ => ⟨fun _ => 0,fun _ => false⟩,fun _ => ⟨fun _ => 0,fun _ => false⟩⟩

theorem sampleFeasible : (submitted sample).feasible sampleD (pack sampleY) := by
  dsimp only [submitted,pack,sampleY,sampleD,sample,flatten]
  norm_num [bit,incoming,sample,sampleY,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.forall_fin_succ]

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model sample) (b := submitted sample) sampleD (pack sampleY) ?_
    sampleFeasible ?_ (h sample)
  · norm_num [model,sample,sampleD]
  · rintro ⟨y,hy,hp,_⟩
    change (fun w k => (y w k).toOperations) = (fun w k => (sampleY w k).toOperations) at hp
    have o : (y 0 0).toOperations = (sampleY 0 0).toOperations := congrFun (congrFun hp 0) 0
    have bad := ((hy.2 0 0).2.2.2 ⟨(0,1),by decide⟩).2.1
    rw [o] at bad
    norm_num [sampleY,sampleD,sample,bit] at bad
theorem full (d : Input p) (h : (model p).accepts d) (v : sameTime d) (y : Plan p) (b : Value p) :
    Reachable (model p) d y b ↔ Reachable (submitted p) d y b := pointwise d h v y b
end
end TripTimes
#print axioms TripTimes.recover
#print axioms TripTimes.balance
#print axioms TripTimes.flag
#print axioms TripTimes.cost
#print axioms TripTimes.exactModel
#print axioms TripTimes.operational
#print axioms TripTimes.pointwise
#print axioms TripTimes.sampleFeasible
#print axioms TripTimes.separation

#print axioms TripTimes.full
