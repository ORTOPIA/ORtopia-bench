import PlanGraph
import Submission
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
namespace FleetLoops
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {p : Parameter} {d : Input p} {n : ℕ}
def arc (f : Fleet n) (i j : Node n) : ℝ :=
  if i ≠ j ∧ f.used i j = true then 1 else 0
def load (f : Fleet n) (i j : Node n) := if i ≠ j then f.load i j else 0
def pad (f : Fleet n) : Fleet n :=
  ⟨fun i j => if i ≠ j then f.used i j else false,load f,f.visit⟩
theorem retain (f : Fleet n) (i j : Node n) (h : i ≠ j) :
    (pad f).used i j = f.used i j ∧ (pad f).load i j = f.load i j := by
  simp [pad,load,h]
theorem bitEdge (f : Fleet n) (i j : Node n) : bit ((pad f).used i j) = arc f i j := by
  by_cases h : i = j <;> simp [bit,pad,arc,h]
theorem recover {f : Fleet n} {b : ℝ} {q : Fin n → ℝ} (h : fleetOk f b q) : pad f = f := by
  have hu : (pad f).used = f.used := by
    funext i j
    by_cases e : i = j
    · subst j
      simp [pad,(h.1 i).1]
    · exact (retain _ _ _ e).1
  have hl : (pad f).load = f.load := by
    funext i j
    by_cases e : i = j
    · subst j
      simp [pad,load,(h.1 i).2]
    · exact (retain _ _ _ e).2
  exact congrArg₂ (fun u l => Fleet.mk u l f.visit) hu hl
def route (f : Fleet n) (b : ℝ) (q : Fin n → ℝ) :=
  (∀ i, (∑ j, arc f j (some i)) = bit (f.visit i) ∧
        (∑ j, arc f (some i) j) = bit (f.visit i)) ∧
  (∑ j, arc f none j) = (∑ j, arc f j none) ∧
  (∀ i, (∑ j, load f j (some i)) - (∑ j, load f (some i) j) = q i) ∧
  (∑ i, load f i none) - (∑ i, load f none i) = -(∑ i, q i) ∧
  (∀ i j, i ≠ j → 0 ≤ load f i j ∧ load f i j ≤ b * arc f i j) ∧
  (∀ i, load f (some i) none = 0)
theorem fleet (f : Fleet n) (b : ℝ) (q : Fin n → ℝ) :
    fleetOk (pad f) b q ↔ route f b q := by
  have da (i : Node n) : arc f i i = 0 := by simp [arc]
  have dl (i : Node n) : load f i i = 0 := by simp [load]
  have du (i : Node n) : (pad f).used i i = false := by simp [pad]
  have fl : (pad f).load = load f := rfl
  have vi : (pad f).visit = f.visit := rfl
  simp only [fleetOk,route,bitEdge,fl,vi,du,dl,and_self,forall_const,true_and,Finset.sum_sub_distrib]
  rw [Fintype.sum_option (arc f none),Fintype.sum_option (fun j => arc f j none),
      Fintype.sum_option (fun i => load f i none),Fintype.sum_option (load f none),da,dl,zero_add,zero_add,
      zero_add,zero_add]
  simp only [and_comm]
def cleared (x : Plan p) : Plan p :=
  ⟨pad x.professional,pad x.supply,fun l => pad (x.localFleet l),x.occasional⟩
def nbit (b : Bool) : Nat := if b then 1 else 0
def eligible (d : Input p) (x : Plan p) :=
  ∀ c k, x.occasional c k = true → d.willing c k = true
def filtered (d : Input p) (x : Plan p) (c : Fin p.homes) (k : Fin p.collectors) : Nat :=
  if d.willing c k = true ∧ x.occasional c k = true then 1 else 0
theorem ncast (b : Bool) : (↑(nbit b) : ℝ) = bit b := by cases b <;> norm_num [nbit,bit]
def carried (d : Input p) (x : Plan p) (l : Fin p.lockers) :=
  ((∑ k, if d.pickup k = some l then d.collectDemand k else 0) +
   (∑ k, if d.pickup k = some l then ∑ c,
       if d.willing c k = true ∧ x.occasional c k = true then d.homeDemand c else 0 else 0)) +
   ∑ c, if (x.localFleet l).visit c = true then d.homeDemand c else 0
def drop (d : Input p) (f : Fleet p.homes) := fun c => if f.visit c = true then d.homeDemand c else 0
def listed (d : Input p) (x : Plan p) (q : Fin p.lockers → ℝ) :=
   eligible d x ∧
   (∀ c, nbit (x.professional.visit c) + (∑ l, nbit ((x.localFleet l).visit c)) +
      (∑ k, filtered d x c k) = 1) ∧
   (∀ k, (∑ c, filtered d x c k) ≤ 1) ∧
   (∀ l, 0 ≤ q l) ∧ (∀ l, q l = carried d x l) ∧
   (∀ l, q l ≤ d.storage l * bit (x.supply.visit l)) ∧
   route x.professional d.professionalCapacity (drop d x.professional) ∧
   route x.supply d.supplyCapacity q ∧
   (∀ l, route (x.localFleet l) (d.localCapacity l) (drop d (x.localFleet l)))
theorem agree (x : Plan p) (q : Fin p.lockers → ℝ) :
    (submitted p).feasible d (x,q) ↔ listed d x q := Iff.rfl
theorem keep {x : Plan p} (h : eligible d x) (c : Fin p.homes) (k : Fin p.collectors) :
    (d.willing c k = true ∧ x.occasional c k = true) ↔ x.occasional c k = true :=
  ⟨And.right,fun hc => ⟨h c k hc,hc⟩⟩
theorem castSelected {x : Plan p} (h : eligible d x) (c : Fin p.homes) (k : Fin p.collectors) :
    (↑(filtered d x c k) : ℝ) = bit (x.occasional c k) := by
  simp only [filtered,keep h]
  exact ncast _
theorem demand {x : Plan p} (h : eligible d x) (l : Fin p.lockers) :
    carried d x l = loadDemand d x l := by
  unfold carried loadDemand
  rw [← Finset.sum_add_distrib]
  simp only [keep h,bit,mul_ite,mul_zero,mul_one,ite_add_ite,add_zero]
theorem nonnegative (ok : legal d) (x : Plan p) (l : Fin p.lockers) :
    0 ≤ loadDemand d x l := by
  have nn (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
  refine add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_)
  · intro k _
    split
    · exact add_nonneg (ok.2.1 k).le (Finset.sum_nonneg fun c _ => mul_nonneg (ok.1 c).le (nn _))
    · exact le_rfl
  · exact fun c _ => mul_nonneg (ok.1 c).le (nn _)
theorem matchPlan (ok : legal d) (x : Plan p) :
    (submitted p).feasible d (x,loadDemand d x) ↔ feasible d (cleared x) := by
  rw [agree]
  have fd (f : Fleet p.homes) : drop d f = (fun c => d.homeDemand c * bit (f.visit c)) := by
    funext c
    simp [bit,drop]
  by_cases h : eligible d x
  · have sum (c : Fin p.homes) :
        (nbit (x.professional.visit c) + (∑ l, nbit ((x.localFleet l).visit c)) +
          (∑ k, filtered d x c k) = 1) ↔
        (bit (x.professional.visit c) + (∑ k, bit (x.occasional c k)) +
          (∑ l, bit ((x.localFleet l).visit c)) = 1) := by
      rw [← Nat.cast_inj (R := ℝ)]
      simp only [Nat.cast_add,Nat.cast_sum,ncast,castSelected h,Nat.cast_one,add_right_comm]
    have single (k : Fin p.collectors) :
        (∑ c, filtered d x c k) ≤ 1 ↔ (∑ c, bit (x.occasional c k)) ≤ 1 := by
      rw [← Nat.cast_le (α := ℝ)]
      simp only [Nat.cast_sum,castSelected h,Nat.cast_one]
    have de : loadDemand d (cleared x) = loadDemand d x := rfl
    have vis {n : ℕ} (f : Fleet n) : (pad f).visit = f.visit := rfl
    unfold listed feasible
    rw [de]
    dsimp only [cleared]
    have allTrue : (Fin p.lockers → True) ↔ True := iff_true_intro (fun _ => trivial)
    simp only [sum,single,demand h,nonnegative ok,fd,fleet,vis,allTrue,true_and]
    exact Iff.rfl
  · exact ⟨fun a => False.elim (h a.1),fun a => False.elim (h a.1)⟩
theorem canonical (x : Plan p) (h : feasible d x) : cleared x = x := by
  have pro := recover h.2.2.2.2.1
  have sup := recover h.2.2.2.2.2.1
  have loc (l : Fin p.lockers) := recover (h.2.2.2.2.2.2 l)
  unfold cleared
  simp only [pro,sup,loc]
theorem unique (x : Plan p) (q : Fin p.lockers → ℝ) (h : (submitted p).feasible d (x,q)) :
    q = loadDemand d x := by
  have a := (agree x q).mp h
  exact funext fun l => (a.2.2.2.2.1 l).trans (demand a.1 l)
def total (f : Fleet n) (c : Arcs n ℝ) :=
  ∑ i, ∑ j, if i ≠ j ∧ f.used i j = true then c i j else 0
theorem fee (f : Fleet n) (c : Arcs n ℝ) : fleetCost (pad f) c = total f c := by
  simp only [fleetCost,total,bitEdge,arc,mul_ite,mul_one,mul_zero]
theorem cost (x : Plan p) (h : eligible d x) :
    (model p).value d (cleared x) = (submitted p).value d (x,loadDemand d x) := by
  have e : (∑ c, ∑ k, d.compensation c k * bit (x.occasional c k)) =
      ∑ k, ∑ c, if d.willing c k = true ∧ x.occasional c k = true then d.compensation c k else 0 := by
    rw [Finset.sum_comm]
    simp only [keep h,bit,mul_ite,mul_one,mul_zero]
  dsimp only [model,cleared]
  simp only [fee,e]
  rfl
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun _ y => cleared y.1}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have he := canonical x (d := d) hx
    have value := cost x (d := d) hx.1
    have project := (matchPlan ok x).mpr (he.symm ▸ hx)
    rw [he] at value
    exact ⟨(x,loadDemand d x),project,he,value.symm⟩
  · intro d ok y hy
    rcases y with ⟨x,q⟩
    have hq := unique x q (d := d) hy
    subst q
    exact ⟨cleared x,(matchPlan ok x).mp hy,rfl,cost x (d := d) hy.1⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨0,0,0⟩
  let f : Fleet 0 := ⟨fun _ _ => true,fun _ _ => 0,fun _ => false⟩
  let d : Input q := ⟨fun _ => 1,fun _ => 1,fun _ => none,fun _ _ => false,fun _ _ => 0,
    fun _ => 1,1,1,fun _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0⟩
  let x : Plan q := ⟨f,f,fun _ => f,fun _ _ => false⟩
  have ok : legal d := by norm_num [legal,d,q]
  refine PlanGraph.candOnly (a := model q) (b := submitted q) d
    (x,loadDemand d x) ok ?_ ?_ (h q)
  · rw [matchPlan ok x]
    norm_num [feasible,fleetOk,cleared,pad,q,d,x,load,bit,Node,Fintype.sum_option,Option.forall]
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    have bad : true = false := (hz.2.2.2.2.1.1 none).1
    contradiction
end
end FleetLoops
#print axioms FleetLoops.retain
#print axioms FleetLoops.bitEdge
#print axioms FleetLoops.recover
#print axioms FleetLoops.fleet
#print axioms FleetLoops.ncast
#print axioms FleetLoops.agree
#print axioms FleetLoops.keep
#print axioms FleetLoops.castSelected
#print axioms FleetLoops.demand
#print axioms FleetLoops.nonnegative
#print axioms FleetLoops.matchPlan
#print axioms FleetLoops.canonical
#print axioms FleetLoops.unique
#print axioms FleetLoops.fee
#print axioms FleetLoops.cost
#print axioms FleetLoops.operational
#print axioms FleetLoops.separation
