import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace DroneLegs
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 4500
variable {p : Parameter} (d : Input p) (x : Plan p)

def Law : Prop := (∀ a, d.horizon + d.roadTime a ≤ d.bigM) ∧
    (∀ f, d.horizon + max (d.flightTime (d.launch f) (node (d.service f)))
       (d.flightTime (node (d.service f)) (d.land f)) ≤ d.bigM)

theorem slack (b : Bool) {a z t m M H : ℝ} (ha : a ≤ H) (hz : 0 ≤ z)
    (hm : H + t ≤ m) (hM : m ≤ M) :
    a + t - m*(1-flag b) ≤ z ↔ a + t - M*(1-flag b) ≤ z := by
  cases b
  · simp only [flag,Bool.false_eq_true,if_false,sub_zero,mul_one]
    constructor <;> intro <;> linarith
  · simp [flag]
theorem start (v : V p) : v.val = 0 ↔ v = source p := by
  constructor <;> intro h
  · exact Fin.ext h
  · subst v; rfl
theorem finish (v : V p) : v.val = p.customers+1 ↔ v = sink p := by
  constructor <;> intro h
  · exact Fin.ext h
  · subst v; rfl
theorem indicator (a : Prop) [Decidable a] (b : Bool) :
    (if a ∧ b then (1:ℝ) else 0) = if a then flag b else 0 := by
  by_cases e : a <;> simp [flag,e]
theorem interior (v : V p) (h : ¬(v = source p ∨ v = sink p)) : ∃ j : C p, v = node j := by
  have a : v.val ≠ 0 := fun e => h (Or.inl ((start _).mp e))
  have b : v.val ≠ p.customers+1 := fun e => h (Or.inr ((finish _).mp e))
  have c : v.val < p.customers+2 := v.isLt
  refine ⟨⟨v.val-1,by omega⟩,Fin.ext ?_⟩
  change v.val = (v.val-1)+1
  omega
theorem middle (j : C p) : ¬(node j = source p ∨ node j = sink p) := by
  rw [←start,←finish]
  have h := j.isLt
  simp only [node,Fin.coe_castSucc,Fin.val_succ]
  rintro (a|a)
  · exact a
  · omega
def z (k : K p) (i j : V p) :=
  (∑ a, if d.tail a = i ∧ d.head a = j ∧ x.ride k a then (1:ℝ) else 0) +
  ∑ f, if d.launch f = i ∧ d.land f = j ∧ x.fly k f then (1:ℝ) else 0
theorem diagonal (ok : accepts d) (k : K p) (v : V p) : z d x k v v = 0 := by
  have a (i : A p) : ¬(d.tail i = v ∧ d.head i = v ∧ x.ride k i) :=
    fun e => (ok.1 i).2.2 (e.1.trans e.2.1.symm)
  have b (i : F p) : ¬(d.launch i = v ∧ d.land i = v ∧ x.fly k i) :=
    fun e => (ok.2.2.1 i).2.2.1 (e.1.trans e.2.1.symm)
  simp [z,a,b]
theorem left {α : Type} [Fintype α] (u w : α → V p) (f : α → Bool) (v : V p) :
    (∑ i, ∑ a, if u a = v ∧ w a = i ∧ f a then (1:ℝ) else 0) =
     ∑ a, if u a = v then flag (f a) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : u a = v <;> cases h : f a <;> simp [e,h,flag]
theorem right {α : Type} [Fintype α] (u w : α → V p) (f : α → Bool) (v : V p) :
    (∑ i, ∑ a, if u a = i ∧ w a = v ∧ f a then (1:ℝ) else 0) =
     ∑ a, if w a = v then flag (f a) else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : w a = v <;> cases h : f a <;> simp [e,h,flag]
theorem flow (ok : accepts d) (k : K p) (v : V p) :
    (∑ i, if i ≠ v then z d x k v i else 0) - (∑ i, if i ≠ v then z d x k i v else 0) =
    throughNode d.tail v (x.ride k) + flightsAt d.launch v (x.fly k) -
    (throughNode d.head v (x.ride k) + flightsAt d.land v (x.fly k)) := by
  have a (i : V p) : (if i ≠ v then z d x k v i else 0) = z d x k v i := by
    by_cases h : i = v <;> simp [h,diagonal _ _ ok]
  have b (i : V p) : (if i ≠ v then z d x k i v else 0) = z d x k i v := by
    by_cases h : i = v <;> simp [h,diagonal _ _ ok]
  simp only [a,b]
  simp only [z,Finset.sum_add_distrib,left,right]
  rfl
theorem costEq : (submitted p).value d x = (model p).value d x := by
  unfold submitted model
  dsimp only
  simp only [cost,visited,delivered,throughNode,indicator,Finset.mul_sum]
  rfl

theorem pointwise (ok : accepts d) (law : Law d) :
    feasible d x ↔ (submitted p).feasible d x := by
  unfold submitted
  dsimp only
  simp only [start,finish,indicator,Nat.cast_add,Nat.cast_ofNat]
  constructor
  · intro h
    refine ⟨h.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro k
      exact ⟨(h.2 k).1,(h.2 k).2.1⟩
    · intro k j
      exact ((h.2 k).2.2.2.2.1 j).1
    · intro k v
      obtain ⟨a,b,c,e⟩ := (h.2 k).2.2.2.2.2.1 v
      exact ⟨a,b,c,e,by rintro rfl; exact ⟨(h.2 k).2.2.1,(h.2 k).2.2.2.1⟩⟩
    · intro k j
      obtain ⟨_,a,b,c,r⟩ := (h.2 k).2.2.2.2.1 j
      exact ⟨b,c,a,r⟩
    · intro k
      exact (h.2 k).2.2.2.2.2.2.1
    · intro k a
      obtain ⟨r,t,c⟩ := (h.2 k).2.2.2.2.2.2.2.1 a
      have b := (h.2 k).2.2.2.2.2.1
      exact ⟨r,(slack (x.road k a) (b _).2.1 (b _).1 le_rfl (law.1 a)).mpr t,c⟩
    · intro k v
      obtain ⟨a,b,c,e,_⟩ := (h.2 k).2.2.2.2.2.2.2.2.2 v
      refine ⟨a,b,fun t => ?_⟩
      rw [if_pos t] at c e
      exact ⟨c,e⟩
    · intro k j
      obtain ⟨_,_,c,e,_⟩ := (h.2 k).2.2.2.2.2.2.2.2.2 (node j)
      rw [if_neg (middle j)] at c e
      exact ⟨c,e⟩
    · intro k f
      have b := (h.2 k).2.2.2.2.2.1
      have c := (h.2 k).2.2.2.2.1 (d.service f)
      obtain ⟨u,w,r⟩ := (h.2 k).2.2.2.2.2.2.2.2.1 f
      exact ⟨(slack (x.fly k f) (b _).2.1 c.2.2.1 (add_le_add le_rfl (le_max_left _ _)) (law.2 f)).mpr u,
        (slack (x.fly k f) c.2.2.2.1 (b _).1 (add_le_add le_rfl (le_max_right _ _)) (law.2 f)).mpr w,r⟩
    · intro k v
      have t := ((h.2 k).2.2.2.2.2.2.2.2.2 v).2.2.2.2
      rw [←flow d x ok] at t
      exact t
  · rintro ⟨u,r,bal,b,st,cap,rd,fm,mid,air,fl⟩
    refine ⟨u,fun k => ?_⟩
    have origin := (b k (source p)).2.2.2.2 rfl
    refine ⟨(r k).1,(r k).2,origin.1,origin.2,?_,?_,cap k,?_,?_,?_⟩
    · intro j
      obtain ⟨a,f,t,g⟩ := st k j
      exact ⟨bal k j,t,a,f,g⟩
    · intro v
      obtain ⟨a,c,e,g,_⟩ := b k v
      exact ⟨a,c,e,g⟩
    · intro a
      obtain ⟨v,t,c⟩ := rd k a
      exact ⟨v,(slack (x.road k a) (b k _).2.1 (b k _).1 le_rfl (law.1 a)).mp t,c⟩
    · intro f
      obtain ⟨v,t,c⟩ := air k f
      have e := st k (d.service f)
      exact ⟨(slack (x.fly k f) (b k _).2.1 e.1 (add_le_add le_rfl (le_max_left _ _)) (law.2 f)).mp v,
        (slack (x.fly k f) e.2.1 (b k _).1 (add_le_add le_rfl (le_max_right _ _)) (law.2 f)).mp t,c⟩
    · intro v
      have t := flow d x ok k v
      have l : throughNode d.tail v (x.ride k) + flightsAt d.launch v (x.fly k) -
          (throughNode d.head v (x.ride k) + flightsAt d.land v (x.fly k)) =
          (if v = source p then dispatch d x k else if v = sink p then -dispatch d x k else 0) :=
        t.symm.trans (fl k v)
      obtain ⟨a,c,e⟩ := fm k v
      refine ⟨a,c,?_⟩
      by_cases hv : v = source p ∨ v = sink p
      · rw [if_pos hv]
        exact ⟨(e hv).1,(e hv).2,l⟩
      · rw [if_neg hv]
        obtain ⟨j,rfl⟩ := interior v hv
        exact ⟨(mid k j).1,(mid k j).2,l⟩
theorem full (d : Input p) (ok : (model p).accepts d) (law : Law d) (y : Plan p) (v : Value p) :
    Reachable (model p) d y v ↔ Reachable (submitted p) d y v := by
  constructor
  · rintro ⟨x,hx,hp,hc⟩
    exact ⟨x,(pointwise d x ok law).mp hx,hp,(costEq d x).trans hc⟩
  · rintro ⟨x,hx,hp,hc⟩
    exact ⟨x,(pointwise d x ok law).mpr hx,hp,(costEq d x).symm.trans hc⟩

abbrev q : Parameter := ⟨0,1,1,0⟩
def sampleD : Input q :=
  ⟨fun _ => 0,fun _ => 1,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,fun _ => 1,
   fun _ _ => 0,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0,1,1,1,1,0,1,1⟩
def sampleX : Plan q :=
  ⟨fun _ _ => false,fun _ _ => false,fun _ _ => false,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => 0,fun _ _ => 0⟩
theorem legalData : (model q).accepts sampleD := by
  norm_num [model,accepts,q,sampleD,A,F,C,K,V,Fin.forall_fin_succ,source,sink]
  all_goals decide
theorem trial : (submitted q).feasible sampleD sampleX := by
  unfold submitted
  dsimp only
  norm_num [q,sampleD,sampleX,V,F,C,K,A,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model q) (b:=submitted q) sampleD sampleX legalData trial ?_ (h q)
  rintro ⟨y,hy,hp,_⟩
  change y = sampleX at hp
  subst y
  have bad := ((hy.2 0).2.2.2.2.2.2.2.1 0).2.1
  norm_num [q,sampleD,sampleX,flag] at bad
end
end DroneLegs
#print axioms DroneLegs.slack
#print axioms DroneLegs.diagonal
#print axioms DroneLegs.flow
#print axioms DroneLegs.costEq
#print axioms DroneLegs.pointwise
#print axioms DroneLegs.full
#print axioms DroneLegs.legalData
#print axioms DroneLegs.trial
#print axioms DroneLegs.separation
