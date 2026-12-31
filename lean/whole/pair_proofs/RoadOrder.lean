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
namespace RoadOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}



def clean (x : Plan p) : Plan p := fun k =>
  {x k with truckOrder := Sum.elim (fun i => (x k).truckOrder (.inl i)) (fun _ => 0)}
theorem undo (x : Plan p) : clean (clean x) = clean x := rfl
theorem natEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem natLe (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem castBit (b : Bool) : ((if b then 1 else 0 : Nat) : ℝ) = bit b := by cases b <;> simp [bit]
theorem nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
theorem chosen (a b : Bool) : bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> norm_num [bit]
theorem single {α : Type} [Fintype α] (f : α → Bool) (i : α) :
    bit (f i) ≤ ∑ a, bit (f a) := Finset.single_le_sum (fun _ _ => nn _) (Finset.mem_univ _)
theorem combine {α : Type} [Fintype α] (f : α → Bool) (b : ℝ) (pos : 0 ≤ b)
    (h : (∑ a, bit (f a)) ≤ 1) (w : ∀ i, bit (f i) ≤ b) : (∑ a, bit (f a)) ≤ b := by
  by_cases e : ∃ i, f i = true
  · obtain ⟨i,hi⟩ := e
    have eq := w i
    simp only [hi,bit,if_true] at eq
    exact h.trans eq
  · push_neg at e
    simp [e,bit,pos]
theorem cap (d : Input p) (r : Route p) :
    (∑ u, ∑ i, ∑ c, d.demand c * bit (r.drone u (.inl i) (.inr c))) =
    ∑ c, ∑ u, d.demand c * served r u c := by
  unfold served
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (c : Customer p) (u : Drone p) => d.demand c * ∑ i : Road p, bit (r.drone u (.inl i) (.inr c)))]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
theorem off (d : Input p) (r : Route p) (h : routeOk d r) (u : Drone p) (c e : Customer p) :
    r.drone u (.inr c) (.inr e) = false := by
  cases a : r.drone u (.inr c) (.inr e)
  · rfl
  · have t := h.2.1 u _ _ a
    contradiction

theorem forward (d : Input p) (x : Plan p) (h : (submitted p).feasible d x) :
    (model p).feasible d (clean x) := by
  dsimp only [submitted] at h
  simp only [ge_iff_le,natEq,natLe,Nat.cast_sum,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat,castBit,mark] at h
  rcases h with ⟨truck,road,fly,land,noAir,clocks,bounds,nt,nd,te,tb,do_,de,db,dc,in_,out,one,start,
    tt,dt,ft,lt,conn,couple,launch,recv,load,virtual,active,mtz,ord,ordF,ordL,fee⟩
  refine ⟨?_,fun c => ⟨in_ c,out c⟩⟩
  intro k
  refine ⟨truck k,?_,(te k).1,(te k).2,fun j a b => tb k j ⟨a,b⟩,?_,?_,fun i u => one k u i,
    ?_,start k,?_,?_,?_,fun i j c u a b => conn k u i c j ⟨a,b⟩,?_,?_,virtual k,
    fun c u => active k u c,fun c => ⟨(bounds k c).1,(bounds k c).2,fee k c⟩⟩
  · rintro u (i|c) (j|e) h
    · exact road k u i j h
    · exact fly k u i e h
    · exact land k u c j h
    · change (x k).drone u (.inr c) (.inr e) = true at h
      rw [noAir k u c e] at h; contradiction
  · intro u
    simp only [Fintype.sum_sum_type]
    exact ⟨do_ k u,de k u⟩
  · rintro u (j|c) a b
    · simp only [Fintype.sum_sum_type]
      exact db k u j ⟨fun e => a (congrArg _ e),fun e => b (congrArg _ e)⟩
    · have z (i j : Customer p) : bit ((clean x k).drone u (.inr i) (.inr j)) = 0 := by simp [clean,noAir,bit]
      simp only [Fintype.sum_sum_type,z,Finset.sum_const_zero,add_zero]
      exact dc k u c
  · intro i
    refine ⟨clocks k i,?_,fun u => nd k u i⟩
    cases i with
    | inl i => exact nt k i
    | inr i => simp [clean]; exact add_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro i j e
    exact ⟨tt k i j e,mtz k i j e,fun u => ⟨(chosen _ _).mpr (couple k u i j e),dt k u i j e⟩⟩
  · intro i c u e
    exact ⟨(single (fun z => (x k).drone u (.inl i) (.inr z)) c).trans (launch k u i),ft k u i c e⟩
  · intro c j u e
    exact ⟨(single (fun z => (x k).drone u (.inr z) (.inl j)) c).trans (recv k u j),lt k u c j e⟩
  · rintro u (i|c) (j|e) h
    · exact ord k u i j h
    · exact ordF k u i e h
    · exact ordL k u c j h
    · contradiction
  · exact (cap d (x k)).symm.trans_le (load k)
theorem backward (d : Input p) (x : Plan p) (h : (model p).feasible d x) :
    (submitted p).feasible d x := by
  dsimp only [submitted]
  simp only [ge_iff_le,natEq,natLe,Nat.cast_sum,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat,castBit,mark]
  rcases h with ⟨r,w⟩
  have air (k : WholeReference.Group p) := (r k).2.1
  have trucks (k : WholeReference.Group p) := (r k).2.2
  have drones (k : WholeReference.Group p) := (trucks k).2.2.2
  have nodes (k : WholeReference.Group p) := (drones k).2.2.2
  have road (k : WholeReference.Group p) := (nodes k).2.2
  have mtz (k : WholeReference.Group p) := (road k).2.2.2.2
  have fee (k : WholeReference.Group p) := (mtz k).2.2.2.2
  refine ⟨fun k => (r k).1,fun k u i j => air k u (.inl i) (.inl j),
    fun k u i c => air k u (.inl i) (.inr c),fun k u c j => air k u (.inr c) (.inl j),
    fun k => off d _ (r k),fun k i => ((nodes k).1 i).1,fun k c => ⟨(fee k c).1,(fee k c).2.1⟩,
    fun k i => ((nodes k).1 (.inl i)).2.1,fun k u i => ((nodes k).1 i).2.2 u,
    fun k => ⟨(trucks k).1,(trucks k).2.1⟩,fun k i e => (trucks k).2.2.1 i e.1 e.2,
    ?_,?_,?_,?_,fun c => (w c).1,fun c => (w c).2,fun k u i => (drones k).2.2.1 i u,
    fun k => (nodes k).2.1,fun k i j e => ((road k).1 i j e).1,fun k u i j e => (((road k).1 i j e).2.2 u).2,
    fun k u i c e => ((road k).2.1 i c u e).2,fun k u c j e => ((road k).2.2.1 c j u e).2,
    fun k u i c j e => (road k).2.2.2.1 i j c u e.1 e.2,
    fun k u i j e => (chosen _ _).mp (((road k).1 i j e).2.2 u).1,?_,?_,
    fun k => (cap d (x k)).trans_le (mtz k).2.1,fun k => (mtz k).2.2.1,fun k u c => (mtz k).2.2.2.1 c u,
    fun k i j e => ((road k).1 i j e).2.1,fun k u i j => (mtz k).1 u (.inl i) (.inl j),
    fun k u i c => (mtz k).1 u (.inl i) (.inr c),fun k u c j => (mtz k).1 u (.inr c) (.inl j),
    fun k c => (fee k c).2.2⟩
  · intro k u; simpa only [Fintype.sum_sum_type] using ((drones k).1 u).1
  · intro k u; simpa only [Fintype.sum_sum_type] using ((drones k).1 u).2
  · intro k u j h
    have eq := (drones k).2.1 u (.inl j) (fun e => h.1 (Sum.inl.inj e)) (fun e => h.2 (Sum.inl.inj e))
    simpa only [Fintype.sum_sum_type] using eq
  · intro k u c
    have z (i j : Customer p) : bit ((x k).drone u (.inr i) (.inr j)) = 0 := by simp [off d _ (r k),bit]
    have eq := (drones k).2.1 u (.inr c) (by simp) (by simp)
    simpa only [Fintype.sum_sum_type,z,Finset.sum_const_zero,add_zero] using eq
  · intro k u i
    refine combine (fun z => (x k).drone u (.inl i) (.inr z)) _ (Finset.sum_nonneg (fun _ _ => nn _))
      ((drones k).2.2.1 i u).1 ?_
    intro z
    dsimp only
    cases e : (x k).drone u (.inl i) (.inr z)
    · exact Finset.sum_nonneg (fun _ _ => nn _)
    · have a := ((road k).2.1 i z u (air k u _ _ e)).1
      rw [e] at a; exact a
  · intro k u i
    refine combine (fun z => (x k).drone u (.inr z) (.inl i)) _ (Finset.sum_nonneg (fun _ _ => nn _))
      ((drones k).2.2.1 i u).2 ?_
    intro z
    dsimp only
    cases e : (x k).drone u (.inr z) (.inl i)
    · exact Finset.sum_nonneg (fun _ _ => nn _)
    · have a := ((road k).2.2.1 z i u (air k u _ _ e)).1
      rw [e] at a; exact a

theorem swap3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
theorem cost (d : Input p) (x : Plan p) : (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  refine Finset.sum_congr rfl ?_
  intro k _
  have turn (u : Drone p) :
      (∑ c, ∑ i, d.airTime i c * bit ((x k).drone u (.inr c) (.inl i))) =
      ∑ i, ∑ c, d.airTime i c * bit ((x k).drone u (.inr c) (.inl i)) := Finset.sum_comm
  have a := swap3 (fun (u : Drone p) i c => d.airTime i c * bit ((x k).drone u (.inl i) (.inr c)))
  have b := swap3 (fun (u : Drone p) i c => d.airTime i c * bit ((x k).drone u (.inr c) (.inl i)))
  simp only [mark,turn,Finset.sum_add_distrib,mul_add]
  rw [a,b]
  simp only [Finset.mul_sum,mul_assoc]

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with observe := fun _ => clean}
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun _ => clean}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,backward d x hx,rfl,cost d x⟩
  · intro d ok x hx
    exact ⟨clean x,forward d x hx,undo x,(cost d x).symm⟩
private abbrev point : Parameter := ⟨1,1,1,1⟩
private def d0 : Input point where
  roadArc := fun i j => decide (i.val < j.val)
  launch := fun i _ => decide (i.val = 0)
  land := fun _ j => decide (j.val = 2)
  roadTime := fun _ _ => 0
  airTime := fun _ _ => 0
  activationCost := 1
  drivingCost := 1
  flyingCost := 1
  waitingCost := 1
  demand := fun _ => 1
  capacity := 1
  due := fun _ => 0
  bigM := 1
private def route : Route point where
  truck := fun i j => decide (i.val+1 = j.val)
  drone := fun _ i j => match i,j with
    | .inl a,.inr _ => decide (a.val = 0)
    | .inr _,.inl b => decide (b.val = 2)
    | _,_ => false
  active := true
  clock := fun _ => 0
  truckOrder := Sum.elim Fin.val (fun _ => 4)
  droneOrder := fun _ => Sum.elim Fin.val (fun _ => 1)
  late := fun _ => 0
  early := fun _ => 0
private theorem legalData : (model point).accepts d0 := by
  norm_num [WholeReference.model, legal, d0, depot, terminal, Customer, Road, point, Fin.forall_fin_succ]
  all_goals decide

private theorem sumAll {A B : Type} {P : A ⊕ B → Prop} :
    (∀ i, P i) ↔ (∀ a, P (.inl a)) ∧ (∀ b, P (.inr b)) := by
  constructor
  · exact fun h => ⟨fun _ => h _,fun _ => h _⟩
  · rintro ⟨h,k⟩ (a|b)
    · exact h a
    · exact k b



theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine PlanGraph.candOnly (a := model point) (b := submitted point) d0
    (fun _ => route) legalData ?_ ?_ (h point)
  · dsimp only [submitted, point]
    norm_num [point,d0,route,Node,Road,Customer,WholeReference.Group,Drone,sumAll,
              Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff,Fin.val_last]
    all_goals decide
  · rintro ⟨y,hy,hp,_⟩
    change y = (fun _ => route) at hp
    subst y
    have bound := ((hy.1 0).2.2.2.2.2.2.2.2.1 (.inr 0)).2.1
    norm_num [route,point] at bound
end
end RoadOrder
#print axioms RoadOrder.undo
#print axioms RoadOrder.combine
#print axioms RoadOrder.cap
#print axioms RoadOrder.forward
#print axioms RoadOrder.backward
#print axioms RoadOrder.cost
#print axioms RoadOrder.operational
#print axioms RoadOrder.separation
