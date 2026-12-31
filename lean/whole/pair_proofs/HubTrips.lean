import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit from WholeReference
open scoped BigOperators
namespace HubTrips
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}

theorem natEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem intEq (a b : Int) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem intLe (a b : Int) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem castIf (P : Prop) [Decidable P] (a b : Nat) :
    ((if P then a else b : Nat) : ℝ) = if P then (a:ℝ) else (b:ℝ) := by split <;> rfl
theorem castIntIf (P : Prop) [Decidable P] (a b : Int) :
    ((if P then a else b : Int) : ℝ) = if P then (a:ℝ) else (b:ℝ) := by split <;> rfl
theorem mark (b : Bool) : (if b then (1:ℝ) else 0) = bit b := rfl
theorem implication (a b : Bool) : bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> norm_num [bit]
theorem valid (b : Bool) : b = false ∨ b = true := by cases b <;> simp
theorem zero (q z : Bool) (h : z = true → q = true) :
    (q = true ∧ z = true) ↔ z = true := ⟨fun e => e.2,fun e => ⟨h e,e⟩⟩
theorem mask (q z : Bool) (c : ℝ) (h : z = true → q = true) :
    (if q then c * bit z else 0) = c * bit z := by
  by_cases hq : q = true
  · rw [if_pos hq]
  · simp [bit,hq,mt h hq]
theorem source {α : Type} [DecidableEq α] (a b i : α) (ne : a ≠ b) :
    (if i = a then (1:ℝ) else 0) - (if i = b then 1 else 0) =
    if i = a then 1 else if i = b then -1 else 0 := by
  by_cases e : i = a
  · simp [e,ne]
  · by_cases f : i = b <;> simp [e,f,Ne.symm ne]

def balance (d : Input p) (x : Plan p) (r : Trip p) (i : N p) : ℝ :=
  (∑ h, if d.hubNode h = i then
        ∑ k, (bit (x.hubUsed r h k) - bit (x.hubUsed r k h)) else 0) +
      (∑ j, (bit (x.arcUsed r i j) - bit (x.arcUsed r j i)))

theorem flow (d : Input p) (x : Plan p) (r : Trip p) (i : N p) :
    (∑ j, bit (x.arcUsed r i j)) +
    (∑ h, ∑ k, if d.hubNode h = i ∧ x.hubUsed r h k then (1:ℝ) else 0) -
    (∑ j, bit (x.arcUsed r j i)) -
    (∑ h, ∑ k, if d.hubNode k = i ∧ x.hubUsed r h k then (1:ℝ) else 0) =
    balance d x r i := by
  rw [Finset.sum_comm (f := fun h k =>
    if d.hubNode k = i ∧ x.hubUsed r h k then (1:ℝ) else 0)]
  unfold balance
  have eq (h : H p) :
      (if d.hubNode h = i then ∑ k, (bit (x.hubUsed r h k) - bit (x.hubUsed r k h)) else 0) =
      (∑ k, if d.hubNode h = i ∧ x.hubUsed r h k then (1:ℝ) else 0) -
      (∑ k, if d.hubNode h = i ∧ x.hubUsed r k h then (1:ℝ) else 0) := by
    by_cases e : d.hubNode h = i <;> simp [e,bit,Finset.sum_sub_distrib]
  simp only [eq]
  simp only [Finset.sum_sub_distrib]
  ring

def missing (d : Input p) (x : Plan p) (r : L p) (a : Path r) (h k : H p) : ℝ :=
  if d.hubAllowed h k then bit (d.pathHub r a h k) * (1-bit (x.opened h k)) else 0

theorem available (d : Input p) (x : Plan p) (r : L p) (a : Path r)
    (ok : ∀ h k, d.pathHub r a h k = true → d.hubAllowed h k = true) :
    ((∀ h k, d.hubAllowed h k = true ∧ d.pathHub r a h k = true →
      bit (x.available r a) ≤ bit (x.opened h k)) ∧
      1 - (∑ h, ∑ k, missing d x r a h k) ≤ bit (x.available r a)) ↔
    (x.available r a = true ↔ ∀ h k, d.pathHub r a h k = true → x.opened h k = true) := by
  have nn (h k : H p) : 0 ≤ missing d x r a h k := by
    unfold missing bit
    split_ifs <;> norm_num
  constructor
  · rintro ⟨hi,lo⟩
    refine ⟨fun e h k hp => (implication _ _).mp (hi h k ⟨ok h k hp,hp⟩) e,?_⟩
    intro all
    have z (h k : H p) : missing d x r a h k = 0 := by
      by_cases hp : d.pathHub r a h k = true
      · simp [missing,bit,hp,all h k hp]
      · simp [missing,bit,hp]
    by_contra e
    norm_num [z,bit,e] at lo
  · intro iff
    refine ⟨fun h k hp => (implication _ _).mpr (fun e => iff.mp e h k hp.2),?_⟩
    by_cases he : x.available r a = true
    · have pos : 0 ≤ ∑ h, ∑ k, missing d x r a h k :=
        Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun k _ => nn h k
      simp [bit,he,pos]
    · have fail := mt iff.mpr he
      push_neg at fail
      obtain ⟨h,k,hp,hc⟩ := fail
      have a1 := Finset.single_le_sum (f := missing d x r a h)
        (fun b _ => nn h b) (Finset.mem_univ k)
      have a2 := Finset.single_le_sum (f := fun i => ∑ j, missing d x r a i j)
        (fun i _ => Finset.sum_nonneg fun j _ => nn i j) (Finset.mem_univ h)
      have bad : missing d x r a h k = 1 := by simp [missing,bit,hp,ok h k hp,hc]
      have pos := a1.trans a2
      rw [bad] at pos
      simp [bit,he,pos]

theorem counted (d : Input p) (x : Plan p) (r : L p) (a : Fin (p.attractive r))
    (ok : ∀ h k, d.pathHub r (.inl a) h k = true → d.hubAllowed h k = true)
    (use : ∀ h k, x.hubUsed (.inr r) h k = true → d.hubAllowed h k = true) :
    (∑ h, ∑ k, if d.hubAllowed h k then bit (d.pathHub r (.inl a) h k) * bit (x.hubUsed (.inr r) h k) else 0) -
    (∑ h, ∑ k, bit (d.pathHub r (.inl a) h k)) -
    (∑ h, ∑ k, if d.hubAllowed h k then (1 - bit (d.pathHub r (.inl a) h k)) * bit (x.hubUsed (.inr r) h k) else 0) =
    ∑ h, ∑ k, if d.pathHub r (.inl a) h k then bit (x.hubUsed (.inr r) h k) - 1 else -bit (x.hubUsed (.inr r) h k) := by
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases e : d.hubAllowed h k = true
  · by_cases q : d.pathHub r (.inl a) h k = true <;> simp [e,q,bit]
  · simp [bit,e,mt (ok h k) e,mt (use h k) e]

theorem cost (d : Input p) (x : Plan p)
    (op : ∀ h k, x.opened h k = true → d.hubAllowed h k = true) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  simp only [mark,fun h k => mask _ _ (d.openingCost h k) (op h k)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

theorem constraints (d : Input p) (ok : (model p).accepts d)
    (distinct : ∀ r, d.origin r ≠ d.dest r) (x : Plan p) :
    (submitted p).feasible d x ↔ (model p).feasible d x := by
  have mp := ok.2.2
  have pm (r : L p) (a : Path r) (h k : H p) :=
    zero _ _ (mp r a h k)
  have src (r : Trip p) (i : N p) := source _ _ i (distinct r)
  have av (r : L p) (a : Path r) := available d x r a (mp r a)
  simp only [submitted,valid,true_and,implies_true,natEq,intEq,ge_iff_le,intLe,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_natCast,
    Nat.cast_sum,castIf,castIntIf,Int.cast_one,Int.cast_zero,Nat.cast_one,Nat.cast_zero,mark]
  constructor
  · rintro ⟨op,fixed,bal,used,arc,openedBy,fl,nn,fee,hi,lo,bound,ct,away,force⟩
    have ho h k := zero _ _ (op h k)
    have hu r h k := zero _ _ (used r h k)
    have ha r i j := zero _ _ (arc r i j)
    have cm r h k := mask _ _ (d.hubCost r h k) (used r h k)
    have am r i j := mask _ _ (d.arcCost r i j) (arc r i j)
    have cnt r a := counted d x r a (mp r (.inl a)) (used (.inr r))
    simp only [ho,mark] at bal
    simp only [hu,ha,mark,flow,src] at fl
    simp only [cm,am] at fee
    simp only [pm,mark,cnt] at force
    refine ⟨op,arc,bal,fixed,fee,fl,?_,fun r a => (av r a).mp ⟨hi r a,lo r a⟩,
      bound,ct,?_,force,nn⟩
    · intro r h k
      exact (implication _ _).mpr fun e => openedBy r h k ⟨used r h k e,e⟩
    · intro r a h k hp
      by_cases e : d.hubAllowed h k = true
      · exact le_sub_iff_add_le.mpr (away r a h k ⟨e,hp⟩)
      · have bad := mt (used (.inr r) h k) e
        cases hc : x.counted r a <;> norm_num [bit,hc,bad]
  · rintro ⟨op,arc,bal,fixed,fee,fl,openedBy,al,bound,ct,away,force,nn⟩
    have used (r : Trip p) (h k : H p) (e : x.hubUsed r h k = true) :=
      op h k ((implication _ _).mp (openedBy r h k) e)
    have ho h k := zero _ _ (op h k)
    have hu r h k := zero _ _ (used r h k)
    have ha r i j := zero _ _ (arc r i j)
    have cm r h k := mask _ _ (d.hubCost r h k) (used r h k)
    have am r i j := mask _ _ (d.arcCost r i j) (arc r i j)
    have cnt r a := counted d x r a (mp r (.inl a)) (used (.inr r))
    refine ⟨op,fixed,?_,used,arc,fun r h k e => (implication _ _).mp (openedBy r h k) e.2,
      ?_,nn,?_,fun r a => ((av r a).mpr (al r a)).1,
      fun r a => ((av r a).mpr (al r a)).2,bound,ct,?_,?_⟩
    · simp only [ho,mark]
      exact bal
    · simp only [hu,ha,mark,flow,src]
      exact fl
    · simp only [cm,am]
      exact fee
    · exact fun r a h k e => le_sub_iff_add_le.mp (away r a h k e.2)
    · simp only [pm,mark,cnt]
      exact force

-- With distinct endpoints, the two prescribed imbalances are compatible.
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ ∀ r, d.origin r ≠ d.dest r}
abbrev candGraph (p : Parameter) := submitted p

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(constraints d ok.1 ok.2 x).mpr hx,rfl,cost d x hx.1⟩
  · intro d ok x hx
    exact ⟨x,(constraints d ok.1 ok.2 x).mp hx,rfl,(cost d x hx.1).symm⟩

theorem pointwise (d : Input p) (ok : (model p).accepts d)
    (distinct : ∀ r, d.origin r ≠ d.dest r) (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,distinct⟩ x v

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1,1,1,fun _ => 1,fun _ => 1⟩
  let d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => false,
    fun _ _ => 1,fun _ _ _ => 1,fun _ _ _ => 1,fun _ => 1,
    fun _ _ _ _ => false,fun _ _ => 1,fun _ _ => 1,1,fun _ _ => true,fun _ _ => true⟩
  let x : Plan p := ⟨fun _ _ => false,fun _ _ _ => false,fun _ _ _ => false,fun _ => 0,
    fun _ _ => true,fun _ _ => true⟩
  refine candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  · dsimp only [submitted,p,d,x]
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have bad := hy.2.2.2.2.2.1 (.inl 0) 0
    norm_num [x,d,bit] at bad
end
end HubTrips
#print axioms HubTrips.flow
#print axioms HubTrips.available
#print axioms HubTrips.counted
#print axioms HubTrips.cost
#print axioms HubTrips.constraints
#print axioms HubTrips.pointwise
#print axioms HubTrips.operational
#print axioms HubTrips.separation
