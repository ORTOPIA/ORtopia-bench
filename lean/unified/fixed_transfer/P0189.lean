import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import PlanGraph
import Submission
import Pilot


-- pairedTime, outTime, backTime. Reduction for every road pair, not just
-- declared air arcs. In the absent cases the exact unused slack is retained.
namespace PairAudit
open WholeReference
noncomputable section
variable {p : Parameter}
def full (d : Input p) (r : Route p) :=
  ∀ i j c u, r.clock (.inl i) - d.bigM *
    (2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)
def gaps (d : Input p) (r : Route p) :=
  ∀ i j c u, (d.launch i c = false ∨ d.land c j = false) →
    r.clock (.inl i)-r.clock (.inl j) ≤
      if r.drone u (.inl i) (.inr c) || r.drone u (.inr c) (.inl j)
      then d.bigM else 2*d.bigM
theorem exactGaps (d : Input p) (r : Route p) (h : routeOk d r) : full d r ↔ gaps d r := by
  have miss (i j c u) (ho : d.launch i c = false ∨ d.land c j = false) :
      r.drone u (.inl i) (.inr c) = false ∨ r.drone u (.inr c) (.inl j) = false := by
    rcases ho with hl|hr
    · left
      cases he : r.drone u (.inl i) (.inr c)
      · rfl
      · have hh : d.launch i c = true := h.2.1 u _ _ he
        simp [hl] at hh
    · right
      cases he : r.drone u (.inr c) (.inl j)
      · rfl
      · have hh : d.land c j = true := h.2.1 u _ _ he
        simp [hr] at hh
  constructor
  · intro H i j c u ho
    have hb := H i j c u
    rcases miss i j c u ho with ha|ha
    · cases he : r.drone u (.inr c) (.inl j) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
    · cases he : r.drone u (.inl i) (.inr c) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
  · intro H i j c u
    by_cases ho : d.launch i c = false ∨ d.land c j = false
    · have hb := H i j c u ho
      rcases miss i j c u ho with ha|ha
      · cases he : r.drone u (.inr c) (.inl j) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
      · cases he : r.drone u (.inl i) (.inr c) <;> simp [ha,he,bit] at hb ⊢ <;> linarith
    · have hl : d.launch i c = true := by
        cases hL : d.launch i c with
        | true => rfl
        | false => exact False.elim (ho (Or.inl hL))
      have hr : d.land c j = true := by
        cases hR : d.land c j with
        | true => rfl
        | false => exact False.elim (ho (Or.inr hR))
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j c u hl hr
-- A spread bound suffices on the raw clock vector.
theorem spread (d : Input p) (r : Route p) (h : routeOk d r) (hm : 0 ≤ d.bigM)
    (bound : ∀ i j, r.clock (.inl i) - r.clock (.inl j) ≤ d.bigM) : full d r := by
  apply (exactGaps d r h).mpr
  intro i j c u _
  split
  · exact bound i j
  · linarith [bound i j]
#print axioms exactGaps
#print axioms spread
end
end PairAudit
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 7800000
namespace Carrier
variable {p : GParam} (d : GInput p) (r : Route p) (x : GPlan p)
def pair := ∀ i j c u,
    r.clock (.inl i) - d.bigM*(2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)
def canon (x : GPlan p) : GPlan p := fun k =>
  {x k with truckOrder := Sum.elim (fun i => (x k).truckOrder (.inl i)) (fun _ => 0)}
theorem air (a b : Node p) : ((∃ i j : Road p,a=.inl i ∧ b=.inl j ∧ d.roadArc i j=true) ∨
    ∃ (i : Road p) (c : Customer p),((a=.inl i ∧ b=.inr c) ∧ d.launch i c=true) ∨
    ((a=.inr c ∧ b=.inl i) ∧ d.land c i=true)) ↔ airArc d a b = true := by
  cases a <;> cases b <;> simp [airArc,and_assoc]
theorem nt (j : Road p) : (j.val≠0 ∧ j.val+1≠p.roadInterior+2) ↔ (j≠depot p ∧ j≠terminal p) := by
  simp only [depot,terminal,Ne,Fin.ext_iff,Fin.val_last,Fin.val_zero];omega
theorem ineq (a b : Bool) : bit a ≤ bit b ↔ (a=true → b=true) := by cases a <;> cases b <;> norm_num [bit]
theorem act (a b : Bool) : bit a = 1-bit b ↔ a ≠ b := by cases a <;> cases b <;> norm_num [bit]
theorem sumBit {I : Type} [Fintype I] (a : I → Bool) {u : ℝ} (hu : 0 ≤ u)
    (one : (∑ i,bit (a i)) ≤ 1) (e : ∀ i,a i=true → bit (a i) ≤ u) : (∑ i,bit (a i)) ≤ u := by
  by_cases h : ∃ i,a i=true
  · obtain ⟨i,h⟩ := h
    exact one.trans (by simpa [bit,h] using e i h)
  · have no : ∀ i, a i ≠ true := fun i q => h ⟨i,q⟩
    simpa [bit,no] using hu
theorem small {I : Type} [Fintype I] (a : I → Bool) (i : I) : bit (a i) ≤ ∑ j,bit (a j) :=
  Finset.single_le_sum (f:=fun j => bit (a j)) (by intro j _;dsimp only [bit];split <;> norm_num) (Finset.mem_univ i)
theorem non {I : Type} [Fintype I] (a : I → Bool) : 0 ≤ ∑ j,bit (a j) :=
  Finset.sum_nonneg (by intro j _;dsimp only [bit];split <;> norm_num)
theorem direction (hd : legal d) (h : routeOk d r) (i : Road p) :
    (∑ j, bit (r.truck i j)) ≤ 1 ∧ (∑ j, bit (r.truck j i)) ≤ 1 := by
  obtain ⟨a,_,o,e,b,_⟩ := h
  have stop := hd.2.2.2.2.2.2.1
  by_cases io : i=depot p
  · subst i
    have no (j) : r.truck j (depot p) ≠ true := fun z => by
      have w := a _ _ z;rw [(stop j).2.1] at w;contradiction
    exact ⟨o.le,by simp [bit,no]⟩
  by_cases ie : i=terminal p
  · subst i
    have no (j) : r.truck (terminal p) j ≠ true := fun z => by
      have w := a _ _ z;rw [(stop j).2.2] at w;contradiction
    exact ⟨by simp [bit,no],e.le⟩
  exact ⟨(b i io ie).2,(b i io ie).1.le.trans (b i io ie).2⟩
theorem cap : (∑ c,∑ u,d.demand c * served r u c) = ∑ c,d.demand c * ∑ u,served r u c := by
  simp only [Finset.mul_sum]
theorem forward (hd : legal d) (h : (gold p).feasible d x) (q : ∀ k,pair d (x k)) :
    (submitted p).feasible d x := by
  dsimp only [submitted]
  simp only [nt,Nat.cast_add,Nat.cast_ofNat]
  have g := h.1
  have tm := fun k => (g k).2.2.2.2.2.2.2.2.2.2.1
  have la := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.1
  have ld := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.1
  have ord := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have uc := fun k => (g k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have bo := fun k => (g k).2.2.2.2.2.2.2.2.1
  refine ⟨fun k => (g k).1,fun k u i j e => (air d i j).mpr ((g k).2.1 u i j e),fun k => ⟨(g k).2.2.1,(g k).2.2.2.1⟩,
    ?_,fun k => (g k).2.2.2.2.2.1,?_,h.2,?_,?_,?_,fun k => (act _ _).mp (uc k).2.1,
    fun k u c => (uc k).2.2.1 c u,fun k i => ⟨(g k).2.2.2.2.2.2.2.2.2.1,(bo k i).1⟩,
    fun k i j e => (tm k i j e).1, fun k u i j e => ((tm k i j e).2.2 u).2,
    fun k u i c e => (la k i c u e).2,fun k u j c e => (ld k c j u e).2,fun k u i j c => q k i j c u,
    ?_,?_,fun k => (uc k).2.2.2⟩
  · intro k j v
    have a := (g k).2.2.2.2.1 j v.1 v.2
    exact ⟨a.1.symm,a.2⟩
  · intro k u j v
    have a := (g k).2.2.2.2.2.2.1 u j v.1 v.2
    exact ⟨a.2,a.1.symm⟩
  · intro k u i j e
    have a := (g k).2.1 _ _ _ e
    exact (ineq _ _).mp ((tm k i j a).2.2 u).1 e
  · intro k u i
    have a := (g k).2.2.2.2.2.2.2.1 i u
    have b := direction d _ hd (g k) i
    refine ⟨?_,b.1,?_,b.2⟩
    · exact sumBit (fun c => (x k).drone u (.inl i) (.inr c)) (non _) a.1
        (fun c e => (la k i c u ((g k).2.1 _ _ _ e)).1)
    · exact sumBit (fun c => (x k).drone u (.inr c) (.inl i)) (non _) a.2
        (fun c e => (ld k c i u ((g k).2.1 _ _ _ e)).1)
  · intro k;have a := (uc k).1;rw [cap] at a;exact a
  · intro k i j
    exact ⟨by exact_mod_cast (bo k (.inl i)).2.1,fun e => (tm k i j e).2.1⟩
  · intro k u i j
    exact ⟨by exact_mod_cast (bo k i).2.2 u,fun e => ord k u i j ((air d i j).mp e)⟩


theorem reverse (h : (submitted p).feasible d x) :
    (gold p).feasible d (canon x) ∧ ∀ k,pair d (canon x k) := by
  dsimp only [submitted] at h
  simp only [nt,Nat.cast_add,Nat.cast_ofNat] at h
  obtain ⟨a,b,c,g,v,u,cus,ride,pairing,cp,ac,atc,clk,t1,t2,t3,t4,t5,od,dd,fee⟩ := h
  refine ⟨⟨?_,cus⟩,fun k i j c u => t5 k u i j c⟩
  intro k
  have r := x k
  refine ⟨a k,fun z i j e => (air d i j).mp (b k z i j e),(c k).1,(c k).2,?_,v k,?_,?_,?_,
    (clk k (.inl (depot p))).1,?_,?_,?_,fun i j c z _ _ => t5 k z i j c,
    fun z i j e => (dd k z i j).2 ((air d i j).mpr e),?_,(act _ _).mpr (ac k),fun c z => atc k z c,fee k⟩
  · intro i n m;exact ⟨(g k i ⟨n,m⟩).1.symm,(g k i ⟨n,m⟩).2⟩
  · intro z i n m;exact ⟨(u k z i ⟨n,m⟩).2.symm,(u k z i ⟨n,m⟩).1⟩
  · intro i z
    have w := pairing k z i
    exact ⟨w.1.trans w.2.1,w.2.2.1.trans w.2.2.2⟩
  · intro i
    refine ⟨(clk k i).2,?_,fun z => ?_⟩
    · cases i with
      | inl i =>
        change ((x k).truckOrder (.inl i) : ℝ) ≤ _
        exact_mod_cast (od k i i).1
      | inr c =>
        change ((0:ℕ):ℝ) ≤ _
        exact_mod_cast (Nat.zero_le (p.roadInterior+2))
    · change ((x k).droneOrder z i : ℝ) ≤ _
      exact_mod_cast (dd k z i i).1
  · intro i j e
    exact ⟨t1 k i j e,(od k i j).2 e,fun z => ⟨(ineq _ _).mpr (ride k z i j),t2 k z i j e⟩⟩
  · intro i c z e
    exact ⟨(small (fun m => (x k).drone z (.inl i) (.inr m)) c).trans (pairing k z i).1,t3 k z i c e⟩
  · intro c j z e
    exact ⟨(small (fun m => (x k).drone z (.inr m) (.inl j)) c).trans (pairing k z j).2.2.1,t4 k z j c e⟩
  · rw [cap];exact cp k
theorem cost : (submitted p).value d x = (gold p).value d x := by
  dsimp only [submitted,gold,WholeReference.model,bit]
  apply Finset.sum_congr rfl;intro k _
  simp only [Finset.mul_sum,mul_assoc]
  apply congrArg₂ (· + ·) _ rfl
  apply congrArg₂ (· + ·) rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
def withPairs (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { gold p with feasible := fun d x => (gold p).feasible d x ∧ ∀ k,pair d (x k),observe := fun _ x => canon x }
def view (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with observe := fun _ x => canon x }

-- Business choices are the same roads and flights for each named truck and
-- drone. No truck order is observed on an aerial-only customer vertex.
def dispatches (x : GPlan p) :=
  fun k => ((x k).active,(x k).truck,(x k).drone,(x k).clock,(x k).late,(x k).early)
theorem exactDispatch (hd : legal d) (v : ℝ) :
    (∃ y : GPlan p, (gold p).feasible d y ∧ (∀ k, PairAudit.full d (y k)) ∧
      dispatches y=dispatches x ∧ (gold p).value d y=v) ↔
    ∃ z : GPlan p, (submitted p).feasible d z ∧ dispatches z=dispatches x ∧
      (submitted p).value d z=v := by
  constructor
  · rintro ⟨y,hy,timing,seen,val⟩
    exact ⟨y,forward d y hd hy timing,seen,(cost d y).trans val⟩
  · rintro ⟨z,hz,seen,val⟩
    obtain ⟨hy,hp⟩ := reverse d z hz
    exact ⟨canon z,hy,hp,seen,(cost d z).symm.trans val⟩
#print axioms exactDispatch
end Carrier
end

namespace Depot26
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000
abbrev p : Parameter := ⟨1,1,1,1⟩
abbrev depart : Road p := 0
abbrev mid : Road p := 1
abbrev finalNode : Road p := ⟨2,by decide⟩
abbrev client : Customer p := 0
def instanceAt (M : ℝ) : Input p where
  roadArc i j := decide ((i.val=0 ∧ (j.val=1 ∨ j.val=2)) ∨ (i.val=1 ∧ j.val=2))
  launch i _ := decide (i.val = 0)
  land _ j := decide (j.val = 1)
  roadTime i j := if i.val=0 ∧ j.val=2 then 0 else 1
  airTime _ _ := 1
  activationCost := 1
  drivingCost := 1
  flyingCost := 1
  waitingCost := 1
  demand _ := 1
  capacity := 1
  due _ := 1
  bigM := M
def trip (M : ℝ) : Route p where
  truck i j := decide (i.val+1=j.val)
  drone _ i j := match i,j with
     | .inl a,.inr _ => decide (a.val=0)
     | .inr _,.inl b => decide (b.val=1)
     | .inl a,.inl b => decide (a.val=1 ∧ b.val=2)
     | _,_ => false
  active := true
  clock i := match i with
     | .inl a => if a.val=0 then 0 else if a.val=1 then 2 else M+3
     | .inr _ => 1
  truckOrder i := Sum.elim Fin.val (fun _ => 0) i
  droneOrder _ i := Sum.elim (fun a => if a.val=0 then 0 else a.val+1) (fun _ => 1) i
  late _ := 0
  early _ := 0

theorem sum3 (f : Road p → ℝ) : ∑ i, f i = f 0 + (f 1 + f ⟨2,by decide⟩) := by
  change (∑ i : Fin 3, f i) = _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  rfl
theorem sum1 (f : Fin 1 → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
theorem sum4 (f : Node p → ℝ) :
    ∑ i, f i = (f (.inl 0) + (f (.inl 1) + f (.inl ⟨2,by decide⟩))) + f (.inr 0) := by
  rw [Fintype.sum_sum_type,sum3,sum1]
theorem dataOK (M : ℝ) : legal (instanceAt M) := by
  refine ⟨by norm_num [instanceAt],by norm_num [instanceAt],by norm_num [instanceAt],
    by norm_num [instanceAt],rfl,rfl,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
  · intro c; fin_cases c <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]

theorem planOK (M : ℝ) (hm : 4 ≤ M) :
    (gold p).feasible (instanceAt M) (fun _ => trip M) := by
  constructor
  · intro k
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
    · intro u i j
      cases i with
      | inl i =>
        cases j with
        | inl j => fin_cases i <;> fin_cases j <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
        | inr c => fin_cases i <;> fin_cases c <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
      | inr c =>
        cases j with
        | inl j => fin_cases c <;> fin_cases j <;> norm_num [trip,airArc,instanceAt,p,depot,terminal]
        | inr b => simp [trip,airArc]
    · simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,Fin.ext_iff]
    · simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,terminal,Fin.ext_iff]
    · intro i
      fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fin.ext_iff]
    · intro u
      simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fintype.sum_sum_type,Fin.ext_iff]
    · intro u j
      cases j with
      | inl i => fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fintype.sum_sum_type,Fin.ext_iff]
      | inr c => fin_cases c <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,depot,terminal,Fintype.sum_sum_type,Fin.ext_iff]
    · intro i u
      fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,Fin.ext_iff]
    · intro i
      cases i with
      | inl i => fin_cases i <;> norm_num [trip,p] <;> intros <;> linarith
      | inr c => norm_num [trip,p]
    · rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [trip,instanceAt,bit,p] <;> linarith
    · intro i c u
      fin_cases i <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,Fin.ext_iff]
    · intro c j u
      fin_cases j <;> simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,Fin.ext_iff]
    · intro i j c u
      fin_cases i <;> fin_cases j <;> norm_num [trip,instanceAt,bit,p]
    · intro u i j
      cases i with
      | inl i =>
        cases j with
        | inl j => fin_cases i <;> fin_cases j <;> norm_num [airArc,trip,instanceAt,bit,p]
        | inr c => fin_cases i <;> norm_num [airArc,trip,instanceAt,bit,p]
      | inr c =>
        cases j with
        | inl j => fin_cases j <;> norm_num [airArc,trip,instanceAt,bit,p]
        | inr b => simp [airArc]
    · simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,served,Fin.ext_iff]
    · norm_num [trip,bit,p,depot,terminal]
    · intro c u
      simp only [served,sum4,sum3,sum1] <;> norm_num [trip,bit,p,served,Fin.ext_iff]
    · intro c
      simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,served,Fin.ext_iff]
  · intro c
    simp only [served,sum4,sum3,sum1] <;> norm_num [trip,instanceAt,bit,p,served,Fin.ext_iff]

-- All active travel totals are bounded by four. No arc may depart from
-- the returning copy of the depot, so its recorded clock may be delayed.
theorem depotSeparation (M : ℝ) (hm : 4 ≤ M) :
    legal (instanceAt M) ∧
    (gold p).feasible (instanceAt M) (fun _ => trip M) ∧
    ¬ ∃ z : GPlan p, (submitted p).feasible (instanceAt M) z ∧
          Carrier.dispatches z = Carrier.dispatches (fun _ => trip M) := by
  refine ⟨dataOK M,planOK M hm,?_⟩
  rintro ⟨z,hz,hc⟩
  have hx := congrFun hc (0 : Group p)
  have clk : (z 0).clock = (trip M).clock := congrArg (fun a => a.2.2.2.1) hx
  have fly : (z 0).drone = (trip M).drone := congrArg (fun a => a.2.2.1) hx
  have h := (Carrier.reverse (instanceAt M) z hz).2 0 finalNode mid client 0
  change (z 0).clock (.inl finalNode) - M*(2-bit ((z 0).drone 0 (.inl finalNode) (.inr client))-
     bit ((z 0).drone 0 (.inr client) (.inl mid))) ≤ (z 0).clock (.inl mid) at h
  rw [clk,fly] at h
  norm_num [trip,bit,finalNode,mid,p] at h <;> linarith
#print axioms dataOK
#print axioms planOK
#print axioms depotSeparation
end
end Depot26


open Depot26
theorem r29checked : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨hd,hx,hn⟩ := Depot26.depotSeparation 4 le_rfl
  refine PlanGraph.refOnly (a:=WholeReference.model Depot26.p) (b:=submitted Depot26.p)
    (instanceAt 4) (fun _ => trip 4) hd hx ?_ (h Depot26.p)
  rintro ⟨z,hz,hobs,_⟩
  exact hn ⟨z,hz,congrArg Carrier.dispatches hobs⟩

#print axioms r29checked
