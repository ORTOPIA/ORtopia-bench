import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
open WholeReference PlanGraph Classical
open private bit accepted pair horizon from WholeReference
open scoped BigOperators
namespace RelayJobs
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
variable {p : Parameter} (d : Input p) (x : Plan p)
theorem maxDay (ok : (model p).accepts d) :
   0 ≤ horizon d ∧ (∀ a, d.latest a ≤ horizon d) ∧
   (if p.jobs=0 then horizon d = 0 else ∃ a, horizon d = d.latest a) := by
  by_cases e : p.jobs=0
  · simp only [horizon,e,if_true,le_refl,true_and,and_true]
    exact fun a => False.elim (by have h := a.isLt; exact Nat.not_lt_zero _ (h.trans_le e.le))
  have non : (Finset.univ : Finset (A p)).Nonempty :=
    ⟨⟨0,Nat.pos_of_ne_zero e⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ d.latest non
  have H : ∃ v : ℝ, (∃ i, v = d.latest i) ∧ ∀ i, d.latest i ≤ v :=
    ⟨_,⟨a,rfl⟩,fun i => ha i (Finset.mem_univ _)⟩
  have J : (∃ i, horizon d = d.latest i) ∧ ∀ i, d.latest i ≤ horizon d := by
    rw [horizon,if_neg e]
    exact Classical.epsilon_spec H
  rw [if_neg e]
  exact ⟨(ok.2.2.2.1 a).2.trans (J.2 a),J.2,J.1⟩
theorem uniqueDay (ok : (model p).accepts d) (v : ℝ) (hv : ∀ i, d.latest i ≤ v)
   (h : if p.jobs=0 then v = 0 else ∃ i, v = d.latest i) : v = horizon d := by
  obtain ⟨_,hx,hy⟩ := maxDay d ok
  split at h <;> rename_i e
  · rw [if_pos e] at hy
    exact h.trans hy.symm
  · rw [if_neg e] at hy
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,eq⟩ := hy
    exact le_antisymm (hx a) (eq.le.trans (hv b))
theorem orders (o : O p) (b : Bool) :
    (∑ a, if d.order a = o ∧ d.pickup a = b ∧ x.selected a then (1:ℝ) else 0) =
      accepted d x o b := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases u : d.order a = o <;> by_cases v : d.pickup a = b <;> simp [u,v,bit]
theorem ground (noLoop : ∀ r a, x.link r (some a) (some a) = false) (r : C p) :
    (∑ a : Option (A p), ∑ b : Option (A p), (a.elim 0 d.duration+d.deadhead r a b)*bit (x.link r a b)) =
     (∑ b, if x.link r none b then 0+d.deadhead r none b else 0) +
       ∑ a, ∑ b, if b ≠ some a ∧ x.link r (some a) b then d.duration a + d.deadhead r (some a) b else 0 := by
  rw [Fintype.sum_option]
  congr 1
  · simp [bit,mul_ite]
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases e : b = some a
    · subst b
      simp [noLoop,bit]
    · simp [e,bit,mul_ite]
theorem air (leg : ∀ h a b, x.flight h a b = true → pair d a b) (h : D p) :
    (∑ a, ∑ b, (d.droneApproach h a + d.flightTime a b)*bit (x.flight h a b)) =
     ∑ a, ∑ b, if d.pickup a = true ∧ d.pickup b = false ∧ d.order a = d.order b ∧ x.flight h a b then
       d.droneApproach h a + d.flightTime a b else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  cases hh : x.flight h a b with
  | false => simp [bit]
  | true => obtain ⟨e,f,g⟩ := leg h a b hh; simp [bit,e,f,g]
theorem side (leg : ∀ h a b, x.flight h a b = true → pair d a b) (h : D p) (a : A p) :
    (∑ b, bit (x.flight h a b)) =
     ∑ b, if d.pickup b = false ∧ d.order a = d.order b ∧ x.flight h a b then (1:ℝ) else 0 := by
  apply Finset.sum_congr rfl
  intro b _
  cases hh : x.flight h a b with
  | false => simp [bit]
  | true => obtain ⟨_,f,g⟩ := leg h a b hh; simp [bit,f,g]
theorem slack (y z : ℝ) : y - y*(1-z) = y*z := by ring
theorem value : (submitted p).value d x = (model p).value d x := by
  unfold submitted model
  dsimp only
  simp only [orders]

theorem forward (ok : (model p).accepts d) (hx : (model p).feasible d x) :
    (submitted p).feasible d x := by
  obtain ⟨sell,leg,one,use,launch,airtime,noLoop,select,sink,atjob,link,total,sync⟩ := hx
  obtain ⟨hz,hu,he⟩ := maxDay d ok
  refine ⟨noLoop,leg,?_,fun r => (sink r).1,fun r => (sink r).2,?_,fun a => (select a).symm,
    ?_,fun r => (total r).2.2.2,?_,?_,?_,one,fun a b e => (use a b e).1,?_,
    ⟨horizon d,hz,hu,he,?_,fun a b e => (use a b e).2⟩,?_,?_,?_,?_,fun h => (airtime h).2⟩
  · intro o
    dsimp only
    rw [orders,orders]
    exact sell o
  · exact fun r a => ⟨(atjob r a).1.symm,(atjob r a).2.1⟩
  · exact fun a => ⟨(sync a).2.2.1,(sync a).2.2.2.1⟩
  · intro r a
    dsimp only
    rw [slack]
    exact (atjob r a).2.2
  · exact fun r a b h => link r a (some b) (fun e => h (Option.some.inj e.symm))
  · exact fun r a => link r a none (by simp)
  · intro h a e
    have l := launch h a e
    rw [side d x leg] at l
    exact l
  · exact fun a => (sync a).2.2.2.2
  · exact fun a => ⟨(sync a).1,(sync a).2.1⟩
  · exact fun r => (total r).1.trans (ground d x noLoop r)
  · exact fun h => (airtime h).1.trans (air d x leg h)
  · exact fun r => ⟨(total r).2.1,(total r).2.2.1⟩
theorem backward (ok : (model p).accepts d) (hx : (submitted p).feasible d x) :
    (model p).feasible d x := by
  obtain ⟨nl,leg,sell,source,sink,flow,sel,cour,last,ready,job,stop,one,rel,launch,
    ⟨m,_,hi,attain,bd,fly⟩,sync,gtime,atime,gb,ab⟩ := hx
  have eq := uniqueDay d ok m hi attain
  subst m
  refine ⟨?_,leg,one,fun a b h => ⟨rel a b h,fly a b h⟩,?_,?_,nl,
    fun a => (sel a).symm,fun r => ⟨source r,sink r⟩,?_,?_,?_,?_⟩
  · intro o
    rw [← orders,← orders]
    exact sell o
  · intro h a e
    rw [side d x leg]
    exact launch h a e
  · exact fun h => ⟨(atime h).trans (air d x leg h).symm, ab h⟩
  · intro r a
    have e := ready r a
    dsimp only at e
    rw [slack] at e
    exact ⟨(flow r a).1.symm,(flow r a).2,e⟩
  · intro r a b e
    cases b with
    | none => exact stop r a
    | some b => exact job r a b (fun h => e (congrArg some h.symm))
  · exact fun r => ⟨(gtime r).trans (ground d x nl r).symm,(gb r).1,(gb r).2,last r⟩
  · exact fun a => ⟨(sync a).1,(sync a).2,(cour a).1,(cour a).2,bd a⟩

theorem equivalent : ∀ q, Equivalent (model q) (submitted q) := by
  intro q
  refine equivalentOfTransfers rfl ?_ ?_
  · intro y h z hz
    exact ⟨z,forward y z h hz,rfl,value y z⟩
  · intro y h z hz
    exact ⟨z,backward y z h hz,rfl,(value y z).symm⟩
end
end RelayJobs
#print axioms RelayJobs.maxDay
#print axioms RelayJobs.uniqueDay
#print axioms RelayJobs.ground
#print axioms RelayJobs.air
#print axioms RelayJobs.value
#print axioms RelayJobs.forward
#print axioms RelayJobs.backward
#print axioms RelayJobs.equivalent
