import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
open private bit summed allowed groupUse cost validCost from WholeReference
open scoped BigOperators
namespace CloudRows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter} {n : Nat}

-- Residual daily throughput is defined precisely on the limited late days.
def active (d : Input p) (g : G p) (t : T p) : Prop :=
  d.limited g t = true ∧ p.firstEnd < t.val

def decode (d : Input p) (x : Plan p) : Plan p :=
  {x with throughput := fun g t => if active d g t then x.throughput g t else 0}

theorem retain (d : Input p) (x : Plan p) :
    (∀ g t, active d g t → (decode d x).throughput g t = x.throughput g t) ∧
    (decode d x).known = x.known ∧ (decode d x).future = x.future ∧
    (decode d x).inventory = x.inventory ∧ (decode d x).freeRows = x.freeRows ∧
    (decode d x).build = x.build ∧ (decode d x).threshold = x.threshold ∧
    (decode d x).excess = x.excess ∧ (decode d x).scenarioCost = x.scenarioCost ∧
    (decode d x).tailCost = x.tailCost :=
  ⟨fun g t h => if_pos h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def mark (b : Bool) : Nat := if b then 1 else 0

theorem castMark (b : Bool) : (mark b : ℝ) = bit b := by cases b <;> simp [mark,bit]

def picks (a : Allocation p n) (i : Fin n) := ∑ l, ∑ t, mark (a.dock i l t)
def ships (a : Allocation p n) (i : Fin n) := ∑ s, mark (a.ship i s)
def center (a : Allocation p n) (l : L p) := ∑ t, ∑ i, mark (a.dock i l t)
def stock (a : Allocation p n) (s : S p) := ∑ i, mark (a.ship i s)
def early (a : Allocation p n) (l : L p) :=
  ∑ t : T p, if t.val ≤ p.firstEnd then ∑ i, mark (a.dock i l t) else 0
def block (d : Input p) (a : Allocation p n) (g : G p) (t : T p) :=
  ∑ l, if d.member g l then ∑ i, mark (a.dock i l t) else 0

theorem count (a : Allocation p n) (i : Fin n) : (picks a i : ℝ) = summed a i := by
  simp only [picks,summed,Nat.cast_sum,castMark]

theorem shipped (a : Allocation p n) (i : Fin n) :
    (ships a i : ℝ) = ∑ s, bit (a.ship i s) := by
  simp only [ships,Nat.cast_sum,castMark]

theorem used (a : Allocation p n) (l : L p) :
    (center a l : ℝ) = ∑ i, ∑ t, bit (a.dock i l t) := by
  simp only [center,Nat.cast_sum,castMark]
  rw [Finset.sum_comm]

theorem inventory (a : Allocation p n) (s : S p) :
    (stock a s : ℝ) = ∑ i, bit (a.ship i s) := by
  simp only [stock,Nat.cast_sum,castMark]

theorem knownEarly (a : Allocation p n) (l : L p) :
    (early a l : ℝ) = ∑ i, ∑ t : T p, if t.val ≤ p.firstEnd then bit (a.dock i l t) else 0 := by
  rw [Finset.sum_comm (f := fun i (t : T p) => if t.val ≤ p.firstEnd then bit (a.dock i l t) else 0)]
  simp only [early,Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.val ≤ p.firstEnd <;> simp [h,Nat.cast_sum,castMark]

theorem usedBlock (d : Input p) (a : Allocation p n) (g : G p) (t : T p) :
    (block d a g t : ℝ) = groupUse d a g t := by
  unfold groupUse
  rw [Finset.sum_comm]
  simp only [block,Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : d.member g l = true <;> simp [h,Nat.cast_sum,castMark]

theorem limit (a : Allocation p n) (i : Fin n) : picks a i ≤ 1 ↔ summed a i ≤ 1 := by
  rw [← count]
  exact_mod_cast Iff.rfl

theorem balance (a : Allocation p n) (i : Fin n) :
    picks a i = ships a i ↔ summed a i = ∑ s, bit (a.ship i s) := by
  rw [← count,← shipped]
  exact_mod_cast Iff.rfl

def amount (d : Demand p n) (a : Allocation p n) : ℝ :=
  ∑ i, ((∑ l, ∑ t, if a.dock i l t then d.dockingCost i t else 0) +
    (∑ s, if a.ship i s then d.shippingCost i s else 0) +
    d.unfilledCost i * (1-(picks a i : ℝ)))

theorem amountCost (d : Demand p n) (a : Allocation p n) : amount d a = cost d a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count, add_right_comm]
  simp only [bit,summed,mul_ite_zero,mul_one]

theorem nonnegative (d : Demand p n) (a : Allocation p n) (hd : validCost d)
    (ha : allowed d a) : 0 ≤ cost d a := by
  have nn (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
  exact Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg
    (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg ((hd i).2.1 t) (nn _))
    (mul_nonneg (hd i).1 (sub_nonneg.mpr (ha i).1)))
    (Finset.sum_nonneg fun s _ => mul_nonneg ((hd i).2.2 s) (nn _))

theorem value (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [model]
  rw [← amountCost]
  rfl

theorem late (d : Input p) (g : G p) (t : T p) :
    (d.limited g t && decide (p.firstEnd < t.val)) = true ↔ active d g t := by
  simp [active]

theorem closed (d : Input p) (x : Plan p) (h : (model p).feasible d x) :
    decode d x = x := by
  have e : (fun g t => if active d g t then x.throughput g t else 0) = x.throughput := by
    funext g t
    have k := (h.2.2.2.1 g t).2
    by_cases ht : active d g t
    · rw [if_pos ht]
    · rw [if_neg ((late d g t).not.mpr ht)] at k
      rw [if_neg ht]
      exact k.symm
  dsimp only [decode]
  rw [e]

theorem project (d : Input p) (ok : (model p).accepts d) (x : Plan p)
    (h : (submitted p).feasible d x) : (model p).feasible d (decode d x) := by
  obtain ⟨one,eq,ctr,supp,er,bld,free,nn,inv,si,cap,res,nt,fc,fs,fo,fe,fr,fi,ft,sc,ne,ex,tail⟩ := h
  refine ⟨fun i => ⟨(limit x.known i).mp (one i),(balance x.known i).mp (eq i),ctr i,supp i⟩,
    fun l => ⟨?_,?_,bld l,nn l⟩,fun s => ⟨?_,si s⟩,?_,?_,tail⟩
  · rw [← knownEarly]
    have a : early x.known l ≤ d.freeRows l := er l
    exact_mod_cast a
  · rw [← used,← Nat.cast_add]
    exact free l
  · rw [← inventory]
    exact inv s
  · intro g t
    constructor
    · intro hl he
      rw [← usedBlock]
      have a : block d x.known g t ≤ d.throughput g t := cap g t ⟨hl,he⟩
      exact_mod_cast a
    · by_cases hl : active d g t
      · rw [if_pos ((late d g t).mpr hl),(retain d x).1 g t hl,← usedBlock]
        exact ⟨res g t hl,nt g t⟩
      · rw [if_neg ((late d g t).not.mpr hl)]
        exact if_neg hl
  · intro w
    have a : allowed (d.future w) (x.future w) :=
      fun i => ⟨(limit _ _).mp (fo w i),(balance _ _).mp (fe w i),
        fun l t h => fc w i l t (.inl h),fs w i⟩
    have c : x.scenarioCost w = cost (d.future w) (x.future w) :=
      (show x.scenarioCost w = amount (d.future w) (x.future w) from sc w).trans (amountCost _ _)
    refine ⟨a,fun i l t h => fc w i l t (.inr h),?_,?_,?_,?_,c,ex w,ne w⟩
    · intro g t h h2
      rw [(retain d x).1 g t ⟨h,h2⟩,← usedBlock]
      exact ft w g t ⟨h,h2⟩
    · intro l
      rw [← used]
      exact fr w l
    · intro s
      rw [← inventory]
      exact fi w s
    · exact c.symm ▸ nonnegative (d.future w) (x.future w) (ok.2.2.2.2.2 w) a

theorem recover (d : Input p) (x : Plan p) (h : (model p).feasible d x) :
    (submitted p).feasible d x := by
  obtain ⟨kn,free,inv,cap,fut,tail⟩ := h
  have fa (w : O p) := (fut w).1
  refine ⟨fun i => (limit _ _).mpr (kn i).1,fun i => (balance _ _).mpr (kn i).2.1,
    fun i => (kn i).2.2.1,fun i => (kn i).2.2.2,?_,fun l => (free l).2.2.1,?_,
    fun l => (free l).2.2.2,?_,fun s => (inv s).2,?_,?_,?_,?_,
    fun w i => (fa w i).2.2.2,fun w i => (limit _ _).mpr (fa w i).1,
    fun w i => (balance _ _).mpr (fa w i).2.1,?_,?_,?_,?_,
    fun w => (fut w).2.2.2.2.2.2.2.2,fun w => (fut w).2.2.2.2.2.2.2.1,tail⟩
  · intro l
    have a := (free l).1
    rw [← knownEarly] at a
    have b : early x.known l ≤ d.freeRows l := by exact_mod_cast a
    exact b
  · intro l
    have a := (free l).2.1
    rw [← used,← Nat.cast_add] at a
    exact a
  · intro s
    have a := (inv s).1
    rw [← inventory] at a
    exact a
  · intro g t ht
    have a := (cap g t).1 ht.1 ht.2
    rw [← usedBlock] at a
    have b : block d x.known g t ≤ d.throughput g t := by exact_mod_cast a
    exact b
  · intro g t ht
    have a := (cap g t).2
    rw [if_pos ((late d g t).mpr ht),← usedBlock] at a
    exact a.1
  · intro g t
    have a := (cap g t).2
    split at a
    · exact a.2
    · exact ge_of_eq a
  · intro w i l t ht
    exact ht.elim ((fa w i).2.2.1 l t) ((fut w).2.1 i l t)
  · intro w l
    have a := (fut w).2.2.2.1 l
    rw [← used] at a
    exact a
  · intro w s
    have a := (fut w).2.2.2.2.1 s
    rw [← inventory] at a
    exact a
  · intro w g t ht
    have a := (fut w).2.2.1 g t ht.1 ht.2
    rw [← usedBlock] at a
    exact a
  · intro w
    have a := (fut w).2.2.2.2.2.2.1
    rw [← amountCost] at a
    exact a

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => decode d x}

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,recover d x hx,closed d x hx,value d x⟩
  · intro d ok x hx
    exact ⟨decode d x,project d ok x hx,rfl,(value d x).symm⟩

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1,1,1,0,1,1,fun _ => 1⟩
  let z : Demand p 1 := ⟨fun _ _ => true,fun _ _ => true,fun _ _ => 1,fun _ => 0,fun _ _ => 1⟩
  let d : Input p := ⟨z,fun _ => z,fun _ _ => true,fun _ _ => true,fun _ _ => 1,
    fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0⟩
  let a : Allocation p 1 := ⟨fun _ _ _ => false,fun _ _ => false⟩
  let x : Plan p := ⟨fun _ => 0,a,fun _ => a,fun _ => 0,fun _ => 0,fun _ _ => 1,
    fun _ => 0,fun _ => 0,0,0⟩
  refine candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · norm_num [p,model,d,z,validCost,Fin.forall_fin_succ]
  · dsimp only [submitted,p,x,a,d,z]
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have bad := (hy.2.2.2.1 0 0).2
    norm_num [p,x,d] at bad
end
end CloudRows
#print axioms CloudRows.retain
#print axioms CloudRows.count
#print axioms CloudRows.knownEarly
#print axioms CloudRows.usedBlock
#print axioms CloudRows.amountCost
#print axioms CloudRows.nonnegative
#print axioms CloudRows.value
#print axioms CloudRows.closed
#print axioms CloudRows.project
#print axioms CloudRows.recover
#print axioms CloudRows.operational
#print axioms CloudRows.separation
