import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 12000000
set_option maxRecDepth 4500
set_option linter.unusedVariables false
set_option autoImplicit false
open WholeReference
noncomputable section
open Classical

open scoped BigOperators
variable {p : Parameter}
private def flag10 (b : Bool) : ℝ := if b = true then 1 else 0
private def pair10 (d : Input p) (a b : A p) : Prop :=
  d.pickup a = true ∧ d.pickup b = false ∧ d.order a = d.order b
private def eps10 (d : Input p) : ℝ :=
  if p.jobs = 0 then 0 else Classical.epsilon (fun v : ℝ => (∃ a, v = d.latest a) ∧ ∀ a, d.latest a ≤ v)
private def sup10 (d : Input p) : ℝ :=
  if p.jobs = 0 then 0 else sSup (Set.range d.latest)
private def member10 (d : Input p) (o : O p) (a : A p) (b : Bool) : ℝ :=
  if d.order a = o ∧ d.pickup a = b then 1 else 0
private def accepted10 (d : Input p) (x : Plan p) (o : O p) (b : Bool) : ℝ :=
  ∑ a, if d.order a = o ∧ d.pickup a = b then flag10 (x.selected a) else 0
private def chosen10 (d : Input p) (x : Plan p) (o : O p) (b : Bool) : ℝ :=
  ∑ a, member10 d o a b * flag10 (x.selected a)
private def flown10 (x : Plan p) (a b : A p) : ℝ := ∑ h, flag10 (x.flight h a b)
private def row10 (x : Plan p) (r : C p) (a : A p) : ℝ :=
  ∑ b, flag10 (x.link r (some a) b)
private def sum10 (x : Plan p) (r : C p) (a : A p) : ℝ :=
  flag10 (x.link r (some a) none) + ∑ b, flag10 (x.link r (some a) (some b))
private def incoming10 (x : Plan p) (r : C p) (a : A p) : ℝ :=
  flag10 (x.link r none (some a)) + ∑ b, flag10 (x.link r (some b) (some a))
private def drive10 (d : Input p) (x : Plan p) (r : C p) : ℝ :=
  ∑ a : Option (A p), ∑ b : Option (A p),
    (a.elim 0 d.duration + d.deadhead r a b) * flag10 (x.link r a b)
private def split10 (d : Input p) (x : Plan p) (r : C p) : ℝ :=
  (∑ a, flag10 (x.link r none (some a)) * d.deadhead r none (some a)) +
    ((∑ a, flag10 (x.link r (some a) none) * (d.duration a + d.deadhead r (some a) none)) +
     ∑ a, ∑ b, flag10 (x.link r (some a) (some b)) * (d.duration a + d.deadhead r (some a) (some b)))

-- The two horizons are the same maximum, also on the empty job set.
private theorem horizons10 (d : Input p) : eps10 d = sup10 d := by
  unfold eps10 sup10
  by_cases h : p.jobs = 0
  · simp [h]
  rw [if_neg h, if_neg h]
  let a : A p := ⟨0,Nat.pos_of_ne_zero h⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ d.latest ⟨a,Finset.mem_univ _⟩
  have he : ∃ v : ℝ, (∃ i, v = d.latest i) ∧ ∀ i, d.latest i ≤ v :=
    ⟨d.latest b,⟨b,rfl⟩,fun i => hb i (Finset.mem_univ i)⟩
  have hh := Classical.epsilon_spec he
  apply Eq.symm
  apply IsGreatest.csSup_eq
  refine ⟨?_,?_⟩
  · obtain ⟨i,hi⟩ := hh.1
    exact ⟨i,hi.symm⟩
  · rintro _ ⟨i,rfl⟩
    exact hh.2 i

private theorem bitcases10 (v : Bool) : flag10 v = 0 ∨ flag10 v = 1 := by
  cases v <;> simp [flag10]
private theorem bitbound10 (v : Bool) : flag10 v ≤ 1 := by
  cases v <;> simp [flag10]
private theorem bitnonneg10 (v : Bool) : 0 ≤ flag10 v := by
  cases v <;> simp [flag10]
private theorem bitone10 (v : Bool) : flag10 v = 1 ↔ v = true := by
  cases v <;> simp [flag10]
private theorem bitzero10 (v : Bool) : flag10 v = 0 ↔ v = false := by
  cases v <;> simp [flag10]
private theorem memberone10 (d : Input p) (o : O p) (a : A p) (b : Bool) :
    member10 d o a b = 1 ↔ d.order a = o ∧ d.pickup a = b := by
  simp [member10]
private theorem match10 (d : Input p) (o : O p) (a b : A p) :
    member10 d o a true * member10 d o b false = 1 ↔ pair10 d a b ∧ d.order a = o := by
  by_cases ha : d.order a = o ∧ d.pickup a = true
  · simp [member10,pair10,ha.1,ha.2,eq_comm (a := o),and_comm]
  · unfold member10 pair10
    rw [if_neg ha,zero_mul]
    constructor
    · intro h; exact False.elim (zero_ne_one h)
    · rintro ⟨⟨h,_,_⟩,k⟩; exact False.elim (ha ⟨k,h⟩)

private theorem sumPair10 (d : Input p) (a b : A p) :
    (∑ o, member10 d o a true * member10 d o b false) =
      (if _ : pair10 d a b then (1:ℝ) else 0) := by
  rw [Finset.sum_eq_single (d.order a)]
  · by_cases hp : pair10 d a b
    · rw [dif_pos hp]; exact (match10 d _ _ _).mpr ⟨hp,rfl⟩
    · rw [dif_neg hp]
      unfold member10
      split
      · next h =>
          rw [if_neg (by
            rintro ⟨ho,ht⟩
            exact hp ⟨h.2,ht,ho.symm⟩)]
          simp
      · simp
  · intro o _ ho
    simp [member10,Ne.symm ho]
  · simp

private theorem onepair10 (d : Input p) (a b : A p) (v : Bool) :
    (flag10 v ≤ ∑ o, member10 d o a true * member10 d o b false) ↔
      (v = true → pair10 d a b) := by
  rw [sumPair10]
  by_cases hp : pair10 d a b
  · rw [dif_pos hp]; exact ⟨fun _ _ => hp,fun _ => bitbound10 v⟩
  · rw [dif_neg hp]; cases v <;> simp [flag10,hp]

private theorem counted10 (d : Input p) (x : Plan p) (o : O p) (b : Bool) :
    chosen10 d x o b = accepted10 d x o b := by
  unfold chosen10 accepted10
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : d.order a = o ∧ d.pickup a = b <;> simp only [member10,h,and_self,if_true,if_false,zero_mul,one_mul]

private theorem driving10 (d : Input p) (x : Plan p) (r : C p) (h : d.deadhead r none none = 0) :
    drive10 d x r = split10 d x r := by
  unfold drive10 split10
  simp only [Fintype.sum_option,Option.elim,h,zero_add,zero_mul,Finset.sum_add_distrib]
  simp only [mul_comm]
  rw [add_left_comm]

private theorem roweq10 (x : Plan p) (r : C p) (a : A p) :
    row10 x r a = sum10 x r a := Fintype.sum_option _
private theorem coleq10 (x : Plan p) (r : C p) (a : A p) :
    (∑ b, flag10 (x.link r b (some a))) = incoming10 x r a := Fintype.sum_option _

private theorem release10 {ι : Type} [Fintype ι] (u : ι → Bool) (t s : ℝ)
    (h : ∑ i, flag10 (u i) ≤ 1) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (t * (∑ i, flag10 (u i)) ≤ s) ↔ (∀ i, u i = true → t ≤ s) := by
  constructor
  · intro hts i hi
    have hf := Finset.single_le_sum (f := fun j => flag10 (u j))
      (fun j _ => bitnonneg10 (u j)) (Finset.mem_univ i)
    change flag10 (u i) ≤ ∑ j, flag10 (u j) at hf
    rw [(bitone10 _).mpr hi] at hf
    rwa [le_antisymm h hf,mul_one] at hts
  · intro hh
    by_cases hp : ∃ i, u i = true
    · obtain ⟨i,hi⟩ := hp
      exact le_trans (mul_le_of_le_one_right ht h) (hh i hi)
    · have hz : (∑ i, flag10 (u i)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        cases he : u i with
        | true => exact False.elim (hp ⟨i,he⟩)
        | false => rfl
      rwa [hz,mul_zero]

private theorem value10 (d : Input p) (x : Plan p) : (model p).value d x = (submitted p).value d x := by
  change (∑ o, d.revenue o * accepted10 d x o true) - (∑ r, d.courierRate r * x.groundTotal r) -
    (∑ h, d.droneRate h * x.airTotal h) =
    (∑ o, ∑ a, member10 d o a true * (d.revenue o * flag10 (x.selected a))) -
      ((∑ r, d.courierRate r * x.groundTotal r) + ∑ h, d.droneRate h * x.airTotal h)
  rw [sub_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [← counted10]
  unfold chosen10
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private def g10 (d : Input p) (x : Plan p) : Prop :=
  (∀ o, accepted10 d x o true ≤ 1 ∧ accepted10 d x o true = accepted10 d x o false) ∧
  (∀ h a b, x.flight h a b = true → pair10 d a b) ∧
  (∀ h, (∑ a, ∑ b, flag10 (x.flight h a b)) ≤ 1) ∧
  (∀ a b, pair10 d a b → flag10 (x.selected a) + flag10 (x.selected b) - 1 ≤ flown10 x a b ∧
    x.droneTime a + d.flightTime a b - (eps10 d + d.flightTime a b) *
    (1 - flown10 x a b) ≤ x.droneTime b) ∧
  (∀ h a, d.pickup a = true → (d.droneReady h + d.droneApproach h a) *
    (∑ b, flag10 (x.flight h a b)) ≤ x.droneTime a) ∧
  (∀ h, x.airTotal h = (∑ a, ∑ b, (d.droneApproach h a + d.flightTime a b) * flag10 (x.flight h a b)) ∧
    0 ≤ x.airTotal h ∧ x.airTotal h ≤ d.droneLimit h) ∧
  (∀ r a, x.link r (some a) (some a) = false) ∧
  (∀ a, flag10 (x.selected a) = ∑ r, row10 x r a) ∧
  (∀ r, (∑ b, flag10 (x.link r none b)) = 1 ∧ (∑ a, flag10 (x.link r a none)) = 1) ∧
  (∀ r a, row10 x r a = (∑ b, flag10 (x.link r b (some a))) ∧
    row10 x r a ≤ 1 ∧ (d.courierReady r + d.deadhead r none (some a)) *
      flag10 (x.link r none (some a)) ≤ x.courierTime a) ∧
  (∀ r a (b : Option (A p)), b ≠ some a →
    x.courierTime a + d.duration a + d.deadhead r (some a) b -
    (d.latest a + d.duration a + d.deadhead r (some a) b) * (1 - flag10 (x.link r (some a) b)) ≤
    b.elim (x.endTime r) x.courierTime) ∧
  (∀ r, x.groundTotal r = drive10 d x r ∧
    0 ≤ x.groundTotal r ∧ x.groundTotal r ≤ d.courierLimit r ∧ 0 ≤ x.endTime r) ∧
  (∀ a, (d.pickup a = true → x.courierTime a + d.duration a * flag10 (x.selected a) ≤ x.droneTime a) ∧
    (d.pickup a = false → x.droneTime a ≤ x.courierTime a) ∧ 0 ≤ x.courierTime a ∧
    x.courierTime a ≤ d.latest a * flag10 (x.selected a) ∧ 0 ≤ x.droneTime a ∧ x.droneTime a ≤ eps10 d)

private def s10 (d : Input p) (x : Plan p) : Prop :=
  (∀ a, flag10 (x.selected a) = 0 ∨ flag10 (x.selected a) = 1) ∧
  (∀ r a, (flag10 (x.link r none (some a)) = 0 ∨ flag10 (x.link r none (some a)) = 1) ∧
    (flag10 (x.link r (some a) none) = 0 ∨ flag10 (x.link r (some a) none) = 1)) ∧
  (∀ r a b, flag10 (x.link r (some a) (some b)) = 0 ∨ flag10 (x.link r (some a) (some b)) = 1) ∧
  (∀ r, flag10 (x.link r none none) = 0 ∨ flag10 (x.link r none none) = 1) ∧
  (∀ h a b, flag10 (x.flight h a b) = 0 ∨ flag10 (x.flight h a b) = 1) ∧
  (∀ a, 0 ≤ x.courierTime a ∧ x.courierTime a ≤ d.latest a * flag10 (x.selected a)) ∧
  (∀ r, 0 ≤ x.endTime r) ∧
  (∀ a, 0 ≤ x.droneTime a ∧ x.droneTime a ≤ sup10 d) ∧
  (∀ r a, flag10 (x.link r none (some a)) ≤ 1 ∧ flag10 (x.link r (some a) none) ≤ 1) ∧
  (∀ r a b, flag10 (x.link r (some a) (some b)) ≤ if a ≠ b then 1 else 0) ∧
  (∀ r, flag10 (x.link r none none) ≤ 1) ∧
  (∀ r a, flag10 (x.link r (some a) (some a)) = 0) ∧
  (∀ o, chosen10 d x o true ≤ 1 ∧ chosen10 d x o true = chosen10 d x o false) ∧
  (∀ r, flag10 (x.link r none none) + (∑ b, flag10 (x.link r none (some b))) = 1) ∧
  (∀ r, flag10 (x.link r none none) + (∑ a, flag10 (x.link r (some a) none)) = 1) ∧
  (∀ r a, incoming10 x r a = sum10 x r a ∧ sum10 x r a ≤ 1) ∧
  (∀ a, (∑ r, sum10 x r a) = flag10 (x.selected a)) ∧
  (∀ r a, flag10 (x.link r none (some a)) = 1 → d.courierReady r + d.deadhead r none (some a) ≤ x.courierTime a) ∧
  (∀ r a b, flag10 (x.link r (some a) (some b)) = 1 →
     x.courierTime a + d.duration a + d.deadhead r (some a) (some b) ≤ x.courierTime b) ∧
  (∀ r a, flag10 (x.link r (some a) none) = 1 →
     x.courierTime a + d.duration a + d.deadhead r (some a) none ≤ x.endTime r) ∧
  (∀ h a b, flag10 (x.flight h a b) ≤ ∑ o, member10 d o a true * member10 d o b false) ∧
  (∀ h, (∑ a, ∑ b, flag10 (x.flight h a b)) ≤ 1) ∧
  (∀ o a b, member10 d o a true * member10 d o b false = 1 →
    flag10 (x.selected a) + flag10 (x.selected b) - 1 ≤ flown10 x a b) ∧
  (∀ h a b, flag10 (x.flight h a b) = 1 → d.droneReady h + d.droneApproach h a ≤ x.droneTime a) ∧
  (∀ o a b, member10 d o a true * member10 d o b false = 1 →
    x.droneTime a - sup10 d + flown10 x a b * (sup10 d + d.flightTime a b) ≤ x.droneTime b) ∧
  (∀ o a, member10 d o a true = 1 → x.courierTime a + d.duration a * flag10 (x.selected a) ≤ x.droneTime a) ∧
  (∀ o a, member10 d o a false = 1 → x.droneTime a ≤ x.courierTime a) ∧
  (∀ r, x.groundTotal r = split10 d x r) ∧
  (∀ r, 0 ≤ x.groundTotal r ∧ x.groundTotal r ≤ d.courierLimit r) ∧
  (∀ h, x.airTotal h = ∑ a, ∑ b, flag10 (x.flight h a b) * (d.droneApproach h a + d.flightTime a b)) ∧
  (∀ h, 0 ≤ x.airTotal h ∧ x.airTotal h ≤ d.droneLimit h)

private theorem gold10 (d : Input p) (x : Plan p) : (model p).feasible d x ↔ g10 d x := Iff.rfl
private theorem cand10 (d : Input p) (x : Plan p) : (submitted p).feasible d x ↔ s10 d x := Iff.rfl

private theorem release_bound10 (x : Plan p) (h : D p) (a : A p)
    (hz : (∑ i, ∑ b, flag10 (x.flight h i b)) ≤ 1) :
    (∑ b, flag10 (x.flight h a b)) ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun i => ∑ b, flag10 (x.flight h i b))
    (fun i _ => Finset.sum_nonneg (fun _ _ => bitnonneg10 _)) (Finset.mem_univ a)) hz

-- Split the virtual arcs off the finite sums and replace each inactive
-- travel inequality using the specified nonnegativity and time bounds.
private theorem fwd10 (d : Input p) (x : Plan p) (hd : (model p).accepts d)
    (hx : g10 d x) : s10 d x := by
  rcases hx with ⟨orders,flights,once,cov,ready,air,self,depart,single,flow,time,ground,bounds⟩
  refine ⟨fun _ => bitcases10 _,fun _ _ => ⟨bitcases10 _,bitcases10 _⟩,
    fun _ _ _ => bitcases10 _,fun _ => bitcases10 _,fun _ _ _ => bitcases10 _,
    fun a => ⟨(bounds a).2.2.1,(bounds a).2.2.2.1⟩,
    fun r => (ground r).2.2.2, ?_,fun _ _ => ⟨bitbound10 _,bitbound10 _⟩,?_,
    fun _ => bitbound10 _,fun r a => (bitzero10 _).mpr (self r a),?_,?_,?_,?_,?_,?_,?_,?_,
    fun h a b => (onepair10 d a b _).mpr (flights h a b), once,?_,?_,?_,?_,?_,?_,
    fun r => ⟨(ground r).2.1,(ground r).2.2.1⟩,?_,fun h => (air h).2⟩
  · intro a
    rw [← horizons10]
    exact (bounds a).2.2.2.2
  · intro r a b
    by_cases hh : a = b
    · subst b
      simp [self,flag10]
    · rw [if_pos hh]; exact bitbound10 _
  · intro o
    rw [counted10,counted10]
    exact orders o
  · intro r; simpa only [Fintype.sum_option] using (single r).1
  · intro r; simpa only [Fintype.sum_option] using (single r).2
  · intro r a
    rw [← coleq10,← roweq10]
    exact ⟨(flow r a).1.symm,(flow r a).2.1⟩
  · intro a
    simp_rw [← roweq10]; exact (depart a).symm
  · intro r a hi
    have h := (flow r a).2.2
    rwa [hi,mul_one] at h
  · intro r a b hi
    by_cases h : a = b
    · subst b
      simp [self,flag10] at hi
    · have h' := time r a (some b) (fun e => h (Option.some.inj e.symm))
      simpa only [hi,sub_self,mul_zero,sub_zero,Option.elim] using h'
  · intro r a hi
    have h := time r a none (by simp)
    simpa only [hi,sub_self,mul_zero,sub_zero,Option.elim] using h
  · intro o a b hm
    exact (cov a b ((match10 d o a b).mp hm).1).1
  · intro h a b hv
    have he := (bitone10 _).mp hv
    have hp := (flights h a b he).1
    exact (release10 (x.flight h a) _ _ (release_bound10 x h a (once h))
      (add_nonneg (hd.2.2.1 h).2 (hd.2.2.2.2.2.1 h a hp))
      (bounds a).2.2.2.2.1).mp (ready h a hp) b he
  · intro o a b hm
    have h := (cov a b ((match10 d o a b).mp hm).1).2
    rw [← horizons10]
    linarith only [h]
  · intro o a hm
    exact (bounds a).1 ((memberone10 d _ _ _).mp hm).2
  · intro o a hm
    exact (bounds a).2.1 ((memberone10 d _ _ _).mp hm).2
  · intro r
    exact (ground r).1.trans (driving10 d x r (hd.2.1 r).2.2)
  · intro h
    simpa only [mul_comm] using (air h).1

private theorem bwd10 (d : Input p) (x : Plan p) (hd : (model p).accepts d)
    (hx : s10 d x) : g10 d x := by
  rcases hx with ⟨_,_,_,_,_,ct,et,dt,_,_,_,self,orders,leave,enter,flow,depart,first,arc,last,
    flights,once,cov,ready,airtime,pick,drop,drive,driveLimit,fly,flyLimit⟩
  refine ⟨?_,fun h a b => (onepair10 d a b _).mp (flights h a b),once,?_,?_,?_,
    fun r a => (bitzero10 _).mp (self r a),?_,?_,?_,?_,?_,?_⟩
  · intro o
    rw [← counted10,← counted10]
    exact orders o
  · intro a b hp
    have hm := (match10 d (d.order a) a b).mpr ⟨hp,rfl⟩
    refine ⟨cov _ a b hm,?_⟩
    rw [horizons10]
    linarith only [airtime _ a b hm]
  · intro h a hp
    apply (release10 (x.flight h a) _ _ (release_bound10 x h a (once h))
      (add_nonneg (hd.2.2.1 h).2 (hd.2.2.2.2.2.1 h a hp)) (dt a).1).mpr
    intro b he
    exact ready h a b ((bitone10 _).mpr he)
  · intro h
    refine ⟨?_,flyLimit h⟩
    simpa only [mul_comm] using fly h
  · intro a
    simp_rw [roweq10]; exact (depart a).symm
  · intro r
    simp only [Fintype.sum_option]
    exact ⟨leave r,enter r⟩
  · intro r a
    rw [roweq10,coleq10]
    refine ⟨(flow r a).1.symm,(flow r a).2,?_⟩
    rcases bitcases10 (x.link r none (some a)) with h|h
    · rw [h,mul_zero]; exact (ct a).1
    · rw [h,mul_one]; exact first r a h
  · intro r a b _
    rcases bitcases10 (x.link r (some a) b) with h|h
    · rw [h,sub_zero,mul_one]
      have hb : 0 ≤ b.elim (x.endTime r) x.courierTime := by
        cases b with
        | none => exact et r
        | some i => exact (ct i).1
      have hl : x.courierTime a ≤ d.latest a :=
        (ct a).2.trans (mul_le_of_le_one_right (hd.2.2.2.1 a).2 (bitbound10 _))
      linarith only [hl,hb]
    · rw [h,sub_self,mul_zero,sub_zero]
      cases b with
      | none => exact last r a h
      | some i => exact arc r a i h
  · intro r
    rw [driving10 d x r (hd.2.1 r).2.2]
    exact ⟨drive r,(driveLimit r).1,(driveLimit r).2,et r⟩
  · intro a
    rw [horizons10]
    exact ⟨fun h => pick _ a ((memberone10 d (d.order a) a true).mpr ⟨rfl,h⟩),
      fun h => drop _ a ((memberone10 d (d.order a) a false).mpr ⟨rfl,h⟩),
      (ct a).1,(ct a).2,dt a⟩

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl ?_ ?_
  · intro d hd x hx
    refine ⟨x,?_,rfl,(value10 d x).symm⟩
    exact (cand10 d x).mpr (fwd10 d x hd ((gold10 d x).mp hx))
  · intro d hd x hx
    refine ⟨x,?_,rfl,value10 d x⟩
    exact (gold10 d x).mpr (bwd10 d x hd ((cand10 d x).mp hx))
end

#print axioms verified
