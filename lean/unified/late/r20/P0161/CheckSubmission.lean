import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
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
variable {p : GParam}
set_option maxHeartbeats 18000000
abbrev Clock (p : GParam) := Plane p → Slot p → ℝ
def startClock (x : GPlan p) : Clock p := fun n m =>
  match x.flight n m with
  | some f => f.depart.val
  | none => ↑(previous (x.arrival n) 0 m)
def Synced (x : GPlan p) (y : Clock p) : Prop :=
   ∀ n m f, x.flight n m = some f → y n m = (f.depart.val:ℝ)
def Flights (d : GInput p) (x : GPlan p) : Prop :=
  (∀ n : Plane p, ∃ m : Slot p, m.val=0 ∧ (x.flight n m).isSome=true) ∧
  ∀ n m, slotOk d x n m
theorem prior {α : Type} (f : Slot p → α) (z : α) (i j : Slot p)
    (e : i.val+1=j.val) : previous f z j = f i := by
  have a : j.val ≠ 0 := by omega
  simp only [previous,a,if_false]
  exact congrArg f (Fin.ext (by simp only [←e,Nat.add_sub_cancel]))
theorem prevSum (f : Slot p → ℝ) (z : ℝ) (m : Slot p) :
    (if m.val=0 then z else ∑ j : Slot p, if j.val+1=m.val then f j else 0) =
    previous f z m := by
  by_cases e : m.val=0
  · simp [e,previous]
  let i : Slot p := ⟨m.val-1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
  have a (j : Slot p) : j.val+1=m.val ↔ j=i := by
    rw [Fin.ext_iff]
    dsimp only [i]
    omega
  simp [previous,e,a,i]
theorem prevTime (f : Slot p → Nat) (m : Slot p) :
    (∑ j : Slot p, if j.val+1=m.val then (f j:ℝ) else 0) = (↑(previous f 0 m):ℝ) := by
  by_cases e : m.val=0
  · simp [e,previous]
  have a := prevSum (fun j => (f j:ℝ)) 0 m
  simpa only [previous,e,if_false] using a
theorem flightSum (u : Option (Flight p)) (f : Node p → Node p → ℝ) :
    (∑ i,∑ j, if (∃ z, u=some z ∧ z.fromNode=i ∧ z.toNode=j) then f i j else 0) =
    u.elim 0 (fun z => f z.fromNode z.toNode) := by
  cases u with
  | none => simp [Option.elim]
  | some v =>
    have a i j : (∃ z, some v=some z ∧ z.fromNode=i ∧ z.toNode=j) ↔
        (v.fromNode=i ∧ v.toNode=j) := by simp
    simp [a,Option.elim,ite_and]
theorem countTel {m : Nat} (a b : Fin m → ℝ)
    (first : ∀ i : Fin m, i.val=0 → a i=1)
    (last : ∀ i : Fin m, i.val+1=m → b i=1)
    (step : ∀ i j : Fin m, i.val+1=j.val → b i=a j) : (∑ i,a i) = ∑ i,b i := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,first 0 rfl,last (Fin.last k) rfl,add_comm]
    exact congrArg (· + (1:ℝ)) (Finset.sum_congr rfl (fun i _ => (step i.castSucc i.succ rfl).symm))
def left (d : GInput p) (x : GPlan p) (n : Plane p) (m : Slot p) : ℝ :=
  if ∃ f, x.flight n m=some f ∧ f.fromNode=d.base n then 1 else 0
def right (d : GInput p) (x : GPlan p) (n : Plane p) (m : Slot p) : ℝ :=
  if ∃ f, x.flight n m=some f ∧ f.toNode=d.base n then 1 else 0
def idle (x : GPlan p) (n : Plane p) (m : Slot p) : ℝ := if x.flight n m=none then 1 else 0
theorem used (d : GInput p) (x : GPlan p) (h : Flights d x)
    (n m f) (e : x.flight n m=some f) :
    f.fromNode ≠ f.toNode ∧ m.val < p.horizon/(d.turnaround+d.minFlight) ∧
    (m.val+1)*d.turnaround + m.val*d.minFlight ≤ f.depart.val ∧
    x.arrival n m = f.depart.val + d.flightTime f.fromNode f.toNode ∧
    previous (x.arrival n) 0 m + d.turnaround ≤ f.depart.val ∧
    x.remaining n m = previous (x.remaining n) (d.maxBattery n) m + x.charge n m - d.energy f.fromNode f.toNode ∧
    x.charge n m ≤ (d.maxBattery n) ∧
    (if m.val = 0 then f.fromNode = d.base n ∧ x.charge n m = 0 else
      (∃ prev, previous (x.flight n) none m = some prev ∧ prev.toNode = f.fromNode) ∧
      x.charge n m ≤ (d.chargeRate n) * (1/10 : ℝ) * (f.depart.val-previous (x.arrival n) 0 m : ℝ) ∧
      (d.charger f.fromNode = false → x.charge n m = 0)) ∧
    (f.toNode ≠ d.base n → ∃ j : Slot p, j.val = m.val+1 ∧ (x.flight n j).isSome = true) := by
  have a := (h.2 n m).2.2.2.2.2
  rw [e] at a
  exact a.2.2
theorem origin (d : GInput p) (x : GPlan p) (h : Flights d x) (n : Plane p) :
    ∃ m : Slot p,m.val=0 ∧ ∃ f,x.flight n m=some f ∧ f.fromNode=d.base n := by
  obtain ⟨i,a,b⟩ := h.1 n
  cases e : x.flight n i with
  | none => simp [e] at b
  | some f =>
    have t := (used d x h n i f e).2.2.2.2.2.2.2.1
    rw [if_pos a] at t
    exact ⟨i,a,f,e,t.1⟩
theorem linked (d : GInput p) (x : GPlan p) (h : Flights d x)
    (n : Plane p) (i j : Slot p) (e : i.val+1=j.val) (g : Flight p) (a : x.flight n j=some g) :
    ∃ f, x.flight n i=some f ∧ f.toNode=g.fromNode := by
  have b := (used d x h n j g a).2.2.2.2.2.2.2.1
  rw [if_neg (show j.val ≠ 0 by omega),prior _ _ _ _ e] at b
  exact b.1
theorem home (d : GInput p) (x : GPlan p) (h : Flights d x) (n : Plane p)
    (i : Slot p) (e : x.flight n i≠none) (a : ¬ ∃ j : Slot p,j.val=i.val+1 ∧ x.flight n j≠none) :
    ∃ f,x.flight n i=some f ∧ f.toNode=d.base n := by
  cases b : x.flight n i with
  | none => exact False.elim (e b)
  | some f =>
    refine ⟨f,rfl,?_⟩
    by_contra c
    obtain ⟨j,dj,bj⟩ := (used d x h n i f b).2.2.2.2.2.2.2.2 c
    exact a ⟨j,dj,fun z => by simp [z] at bj⟩
theorem balanced (d : GInput p) (x : GPlan p) (h : Flights d x) (n : Plane p) :
    (∑ i,left d x n i) = ∑ i,right d x n i := by
  apply add_right_cancel (b := ∑ i,idle x n i)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply countTel
  · intro i e
    obtain ⟨m,u,f,b,c⟩ := origin d x h n
    have r : i=m := Fin.ext (e.trans u.symm)
    simp [left,idle,r,b,c]
  · intro i e
    cases r : x.flight n i with
    | none => simp [right,idle,r]
    | some f =>
      obtain ⟨g,b,c⟩ := home d x h n i (by simp [r]) (by rintro ⟨j,v,_⟩;omega)
      rw [r] at b
      obtain rfl := Option.some.inj b
      simp [right,idle,r,c]
  · intro i j e
    cases r : x.flight n j with
    | none =>
      cases u : x.flight n i with
      | none => simp [left,right,idle,r,u]
      | some f =>
        have a : ¬ ∃ m : Slot p,m.val=i.val+1 ∧ x.flight n m≠none := by
          rintro ⟨m,b,c⟩
          have z : m=j := Fin.ext (b.trans e)
          exact c (z.symm ▸ r)
        obtain ⟨g,b,c⟩ := home d x h n i (by simp [u]) a
        rw [u] at b
        obtain rfl := Option.some.inj b
        simp [right,left,idle,r,u,c]
    | some g =>
      obtain ⟨f,b,c⟩ := linked d x h n i j e g r
      simp [right,left,idle,b,r,c]
theorem slotBound (d : GInput p) (hd : (gold p).accepts d) (m : Slot p) (f : Flight p)
    (a : d.allowedArc f.fromNode f.toNode = true) (b : (m.val+1)*d.turnaround + m.val*d.minFlight ≤ f.depart.val)
    (c : f.depart.val + d.flightTime f.fromNode f.toNode ≤ p.horizon) :
    m.val < p.horizon/(d.turnaround+d.minFlight) := by
  have e := hd.2.2.1 f.fromNode f.toNode a
  have u : 0 < d.turnaround+d.minFlight := Nat.add_pos_right _ hd.2.1
  have q : (m.val+1)*(d.turnaround+d.minFlight) ≤ p.horizon := by
    rw [Nat.mul_add,Nat.succ_mul _ d.minFlight]
    omega
  exact (Nat.le_div_iff_mul_le u).mpr q
theorem cost (d : GInput p) (x : GPlan p) (y : Clock p) :
    (gold p).value d x = (submitted p).value d (x,y) := by
  dsimp only [gold,model,submitted]
  simp only [flightSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro g _
    cases x.ticket g <;> simp
  · apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    cases x.flight n m <;> rfl
def arrivalSynced (d : GInput p) (x : GPlan p) :=
  ∀ n m f, x.flight n m = some f →
   x.arrival n m = f.depart.val + d.flightTime f.fromNode f.toNode
theorem jet (d : GInput p) (x : GPlan p) (a : arrivalSynced d x)
    (n : Plane p) (m : Slot p) (i j : Node p) (t : Time p) :
    (if ∃ f, x.flight n m=some f ∧ f.fromNode=i ∧ f.toNode=j ∧ f.depart.val<t.val ∧
      t.val ≤ f.depart.val + d.flightTime f.fromNode f.toNode then (1:ℝ) else 0) =
    (airborne x n m i j t:ℝ) := by
  cases e : x.flight n m with
  | none => simp [airborne,e]
  | some f => simp [airborne,e,a n m f e]
theorem onGround (d : GInput p) (x : GPlan p) (a : arrivalSynced d x)
    (n : Plane p) (i : Node p) (t : Time p) :
    ((if d.base n=i then (1:ℝ) else 0) + ∑ m,
      ((if ∃ f, x.flight n m=some f ∧ f.toNode=i ∧ f.depart.val+d.flightTime f.fromNode f.toNode<t.val
          then 1 else 0) -
       (if ∃ f, x.flight n m=some f ∧ f.fromNode=i ∧ f.depart.val<t.val then 1 else 0))) =
    (parked d x n i t:ℝ) := by
  rw [parked,Int.cast_add,Int.cast_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro m _
    cases e : x.flight n m with
    | none => simp
    | some f => simp [a n m f e]
theorem ticketCount (x : GPlan p) (n : Plane p) (m : Slot p) (g : Group p) :
    (∃ z, x.ticket g=some z ∧ n=z.plane ∧
      (z.first=m ∨ (z.twoLeg=true ∧ z.first.val+1=m.val))) ↔ carries x n m g = true := by
  cases e : x.ticket g with
  | none => simp [carries,e]
  | some z => simp [carries,e]
              <;> tauto
theorem seatIff (d : GInput p) (x : GPlan p) (z : ∀ g u, x.ticket g=some u → ticketOk d x g u)
    (n : Plane p) (m : Slot p) :
    ((∑ g, if carries x n m g then (1:ℝ) else 0) ≤ (if x.flight n m≠none then 2 else 0) ∧
     (∑ g, if carries x n m g then (d.passengers g:ℝ) else 0) ≤
         (if x.flight n m≠none then ((d.seats n):ℝ) else 0)) ↔
    ((∑ g, if carries x n m g then (1:Nat) else 0) ≤ 2 ∧
     (∑ g, if carries x n m g then d.passengers g else 0) ≤ (d.seats n)) := by
  by_cases e : x.flight n m≠none
  · rw [if_pos e,if_pos e]
    have a : ((∑ g, if carries x n m g then 1 else 0:Nat):ℝ) ≤ (2:ℝ) ↔
        (∑ g, if carries x n m g then (1:Nat) else 0) ≤ 2 := by norm_cast
    have b : ((∑ g, if carries x n m g then d.passengers g else 0:Nat):ℝ) ≤ ((d.seats n):ℝ) ↔
        (∑ g, if carries x n m g then d.passengers g else 0) ≤ (d.seats n) := by norm_cast
    push_cast at a b
    exact and_congr a b
  have a : x.flight n m = none := not_not.mp e
  have b (g : Group p) : ¬ carries x n m g = true := by
    intro h
    obtain ⟨u,w,rfl',r⟩ := (ticketCount x n m g).mpr h
    obtain ⟨f,hf,_,_,_,_,q⟩ := z g u w
    subst n
    rcases r with r|⟨r,c⟩
    · subst m
      simp [a] at hf
    · rw [if_pos r] at q
      obtain ⟨j,s,t,hs,_⟩ := q.2.2.2
      have g : j=m := Fin.ext (t.trans c)
      simp [g,a] at hs
  simp [b,a]
def Connections (d : GInput p) (x : GPlan p) (y : Clock p) : Prop :=
  (∀ n m f, x.flight n m=some f →
    d.allowedArc f.fromNode f.toNode = true ∧
    (f.fromNode = d.base n → ∃ t, Returns d (d.base n) f.toNode t ∧
      f.depart.val + d.flightTime f.fromNode f.toNode + t ≤ p.horizon) ∧
    f.fromNode ≠ f.toNode ∧
    (m.val+1)*d.turnaround + m.val*d.minFlight ≤ f.depart.val ∧
    f.depart.val + d.flightTime f.fromNode f.toNode ≤ p.horizon) ∧
  (∀ n, (∃ i:Slot p, i.val=0 ∧ ∃ f,x.flight n i=some f ∧ f.fromNode=d.base n) ∧
     ∀ i j:Slot p, j.val=i.val+1 ∧ x.flight n j≠none → x.flight n i≠none) ∧
  (∀ n (i j : Slot p) v, j.val=i.val+1 ∧ (∃ g,x.flight n j=some g ∧ g.fromNode=v) →
      ∃ f,x.flight n i=some f ∧ f.toNode=v) ∧
  (∀ n i, x.flight n i≠none ∧ (¬∃ j:Slot p, j.val=i.val+1 ∧ x.flight n j≠none) →
      ∃ f,x.flight n i=some f ∧ f.toNode=d.base n) ∧
  (∀ n, (∑ i,left d x n i) = ∑ i,right d x n i) ∧
  (∀ n m, if x.flight n m ≠ none then
    (∃ f, x.flight n m=some f ∧ y n m = (f.depart.val:ℝ) ∧
      x.arrival n m = f.depart.val + d.flightTime f.fromNode f.toNode)
    else (x.arrival n m:ℝ) = ↑(previous (x.arrival n) 0 m) ∧
      y n m = ↑(previous (x.arrival n) 0 m)) ∧
  (∀ n m, (0 ≤ y n m ∧ y n m ≤ ↑(x.arrival n m)) ∧ x.arrival n m ≤ p.horizon ∧
      ↑(previous (x.arrival n) 0 m) + (if x.flight n m≠none then (d.turnaround:ℝ) else 0) +
      (x.flight n m).elim 0 (fun f => (d.flightTime f.fromNode f.toNode:ℝ)) ≤ (x.arrival n m:ℝ)) ∧
  (∀ n m,x.remaining n m = previous (x.remaining n) (d.maxBattery n) m + x.charge n m -
      (x.flight n m).elim 0 (fun f => d.energy f.fromNode f.toNode) ∧
      ((d.minBattery n) ≤ x.remaining n m ∧ x.remaining n m ≤ (d.maxBattery n)) ∧
      previous (x.remaining n) (d.maxBattery n) m + x.charge n m ≤ (d.maxBattery n)) ∧
  (∀ n m, (0 ≤ x.charge n m ∧ x.charge n m ≤ (if x.flight n m≠none then (d.maxBattery n) else 0)) ∧
    (if m.val=0 then x.charge n m=0 else
      x.charge n m ≤ min (if ∃ f,x.flight n m=some f ∧ d.charger f.fromNode=true then (d.maxBattery n) else 0)
        ((d.chargeRate n)/10*(y n m - ↑(previous (x.arrival n) 0 m)))))
theorem fromGold (d : GInput p) (x : GPlan p) (h : Flights d x) :
    Connections d x (startClock x) := by
  have hnone n m (e : x.flight n m=none) :
      x.charge n m=0 ∧ x.remaining n m=previous (x.remaining n) (d.maxBattery n) m ∧
      x.arrival n m=previous (x.arrival n) 0 m ∧ m.val≠0 := by
    have a := (h.2 n m).2.2.2.2.2
    rw [e] at a
    exact a
  refine ⟨?_,fun n => ⟨origin d x h n,?_⟩,?_,fun n i e => home d x h n i e.1 e.2,balanced d x h,?_,?_,?_,?_⟩
  · intro n m f e
    have a := used d x h n m f e
    have b := (h.2 n m).2.2.2.2.2
    rw [e] at b
    exact ⟨b.1,b.2.1,a.1,a.2.2.1,a.2.2.2.1.symm.trans_le (h.2 n m).2.2.2.2.1⟩
  · rintro i j ⟨e,g⟩
    cases z : x.flight n j with
    | none => exact False.elim (g z)
    | some f =>
      obtain ⟨v,a,_⟩ := linked d x h n i j e.symm f z
      simp [a]
  · rintro n i j v ⟨e,g,z,rfl⟩
    exact linked d x h n i j e.symm g z
  · intro n m
    cases e : x.flight n m with
    | none => simp [startClock,e,(hnone n m e).2.2.1]
    | some f => simp [startClock,e,(used d x h n m f e).2.2.2.1]
  · intro n m
    have bound := (h.2 n m).2.2.2.2.1
    cases e : x.flight n m with
    | none =>
      rw [(hnone n m e).2.2.1] at bound
      simp [startClock,e,(hnone n m e).2.2.1,bound,Option.elim]
    | some f =>
      have a := used d x h n m f e
      refine ⟨?_,bound,?_⟩
      · simp [startClock,e,a.2.2.2.1]
      · simp only [e,ne_eq,Option.some_ne_none,not_false_eq_true,if_true,Option.elim,a.2.2.2.1]
        exact_mod_cast Nat.add_le_add_right a.2.2.2.2.1 (d.flightTime f.fromNode f.toNode)
  · intro n m
    refine ⟨?_,⟨(h.2 n m).1,(h.2 n m).2.1⟩,(h.2 n m).2.2.2.1⟩
    cases e : x.flight n m with
    | none => simp [Option.elim,(hnone n m e).1,(hnone n m e).2.1]
    | some f => exact (used d x h n m f e).2.2.2.2.2.1
  · intro n m
    cases e : x.flight n m with
    | none => simp [startClock,e,(hnone n m e).1]
    | some f =>
      have a := (used d x h n m f e).2.2.2.2.2.2
      refine ⟨⟨(h.2 n m).2.2.1,by simpa using a.1⟩,?_⟩
      have b := a.2.1
      split
      · next z => rw [if_pos z] at b; exact b.2
      · next z =>
        rw [if_neg z] at b
        apply le_min
        · cases c : d.charger f.fromNode
          · simp [c,b.2.2 c]
          · simpa [c] using a.1
        · simpa [startClock,e,mul_one_div] using b.2.1
theorem toGold (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (y : Clock p)
    (h : Connections d x y) : Flights d x ∧ Synced x y := by
  obtain ⟨edge,start,link,home,_,arrival,lims,energy,charge⟩ := h
  have arr n m f (e : x.flight n m=some f) :
      y n m=(f.depart.val:ℝ) ∧ x.arrival n m=f.depart.val+d.flightTime f.fromNode f.toNode := by
    have a := arrival n m
    simpa [e] using a
  refine ⟨⟨?_,?_⟩,fun n m f e => (arr n m f e).1⟩
  · intro n
    obtain ⟨i,e,f,t,_⟩ := (start n).1
    exact ⟨i,e,by simp [t]⟩
  · intro n m
    have a := energy n m
    have b := charge n m
    have c := lims n m
    refine ⟨a.2.1.1,a.2.1.2,b.1.1,a.2.2,c.2.1,?_⟩
    cases e : x.flight n m with
    | none =>
      have q := b.1.2
      simp [e] at q
      have u := le_antisymm q b.1.1
      have v := arrival n m
      simp [e] at v
      refine ⟨u,?_,v.1,?_⟩
      · simpa [e,u,Option.elim] using a.1
      · intro f
        obtain ⟨i,g,j,k,_⟩ := (start n).1
        have eq : i=m := Fin.ext (g.trans f.symm)
        simp [eq,e] at k
    | some f =>
      obtain ⟨arc,rt,u,v,w⟩ := edge n m f e
      obtain ⟨t,r⟩ := arr n m f e
      have lim := c.2.2
      simp [e,r,Option.elim] at lim
      have up := b.1.2
      simp [e] at up
      refine ⟨arc,rt,u,slotBound d hd m f arc v w,v,r,?_,?_,up,?_,?_⟩
      · exact_mod_cast lim
      · simpa [Option.elim,e] using a.1
      · have q := b.2
        split
        · next j =>
          obtain ⟨i,g,l,k,r0⟩ := (start n).1
          have eq : i=m := Fin.ext (g.trans j.symm)
          rw [eq,e] at k
          obtain rfl := Option.some.inj k
          exact ⟨r0,by simpa [j] using q⟩
        · next j =>
          rw [if_neg j] at q
          have q1 := q.trans (min_le_left _ _)
          have q2 := q.trans (min_le_right _ _)
          let i : Slot p := ⟨m.val-1,by omega⟩
          have gg : i.val+1=m.val := by dsimp [i];omega
          refine ⟨?_,?_,?_⟩
          · rw [prior _ _ _ _ gg]
            exact link n i m f.fromNode ⟨gg.symm,f,e,rfl⟩
          · simpa [t,mul_one_div] using q2
          · intro cc
            simp [e,cc] at q1
            exact le_antisymm q1 b.1.1
      · intro z
        by_contra r0
        have no : ¬∃ j:Slot p,j.val=m.val+1 ∧ x.flight n j ≠ none := by
          rintro ⟨j,g,rj⟩
          apply r0
          refine ⟨j,g,?_⟩
          cases u0 : x.flight n j <;> simp [u0] at rj ⊢
        obtain ⟨l,o,o2⟩ := home n m ⟨by simp [e],no⟩
        rw [e] at o
        exact z ((Option.some.inj o) ▸ o2)
def TicketInfo (d : GInput p) (x : GPlan p) (y : Clock p) :=
  (∀ g (z:Ticket p) n m, ((x.ticket g=some z ∧ n=z.plane) ∧ z.first=m) →
     if z.twoLeg then ∃ (i:Node p), d.allowTransfer g i = true ∧ ∃ (j:Slot p),
       i≠d.origin g ∧ i≠d.destination g ∧ j.val=m.val+1 ∧
       (∃ f,x.flight n m=some f ∧ f.fromNode=d.origin g ∧ f.toNode=i) ∧
       (∃ r,x.flight n j=some r ∧ r.fromNode=i ∧ r.toNode=d.destination g)
     else ∃ f,x.flight n m=some f ∧ f.fromNode=d.origin g ∧ f.toNode=d.destination g) ∧
  (∀ g (z:Ticket p) n m, ((x.ticket g=some z ∧ n=z.plane) ∧ z.first=m) →
     (↑(previous (x.arrival n) 0 m):ℝ) ≤ (d.requestTime g:ℝ) ∧ (d.requestTime g:ℝ) ≤ y n m ∧
     y n m ≤ min (d.latest g:ℝ) ((d.requestTime g:ℝ)+(d.maxWait g:ℝ))) ∧
  (∀ g (z:Ticket p) n m (j:Slot p),
     (((x.ticket g=some z ∧ n=z.plane) ∧ z.first=m) ∧ z.twoLeg=true ∧ j.val=m.val+1) →
       y n j-(x.arrival n m:ℝ) = (d.turnaround:ℝ))

theorem tickets (d : GInput p) (x : GPlan p) (y : Clock p) (a : Synced x y) :
    TicketInfo d x y ↔ (∀ g z, x.ticket g=some z → ticketOk d x g z) := by
  constructor
  · rintro ⟨trip,clock,fast⟩ g z h
    have f0 := trip g z _ _ ⟨⟨h,rfl⟩,rfl⟩
    have f1 := clock g z _ _ ⟨⟨h,rfl⟩,rfl⟩
    split at f0
    · next u =>
      obtain ⟨i,b,j,e,r,v,⟨f,w,k,l⟩,s,t,c,dest⟩ := f0
      have eq := fast g z _ _ j ⟨⟨⟨h,rfl⟩,rfl⟩,u,v⟩
      rw [a _ _ _ w] at f1
      rw [a _ _ _ t,sub_eq_iff_eq_add,add_comm (d.turnaround:ℝ)] at eq
      rw [le_min_iff] at f1
      refine ⟨f,w,k,by exact_mod_cast f1.1,by exact_mod_cast f1.2.1,?_,?_⟩
      · exact le_min (by exact_mod_cast f1.2.2.1) (by exact_mod_cast f1.2.2.2)
      · rw [if_pos u,l]
        exact ⟨b,e,r,j,s,v,t,c,dest,by exact_mod_cast eq⟩
    · next u =>
      obtain ⟨f,w,k,l⟩ := f0
      rw [a _ _ _ w] at f1
      rw [le_min_iff] at f1
      refine ⟨f,w,k,by exact_mod_cast f1.1,by exact_mod_cast f1.2.1,?_,by simpa [u] using l⟩
      exact le_min (by exact_mod_cast f1.2.2.1) (by exact_mod_cast f1.2.2.2)
  · intro tk
    refine ⟨?_,?_,?_⟩
    · rintro g z n m ⟨⟨h,rfl⟩,rfl⟩
      obtain ⟨f,w,k,_,_,_,q⟩ := tk g z h
      split
      · next u =>
        rw [if_pos u] at q
        obtain ⟨b,e,r,j,s,v,t,c,dest,_⟩ := q
        exact ⟨f.toNode,b,j,e,r,v,⟨f,w,k,rfl⟩,s,t,c,dest⟩
      · next u =>
        rw [if_neg u] at q
        exact ⟨f,w,k,q⟩
    · rintro g z n m ⟨⟨h,rfl⟩,rfl⟩
      obtain ⟨f,w,_,u,v,b,_⟩ := tk g z h
      rw [a _ _ _ w,le_min_iff]
      rw [le_min_iff] at b
      exact ⟨by exact_mod_cast u,by exact_mod_cast v,by exact_mod_cast b.1,by exact_mod_cast b.2⟩
    · rintro g z n m j ⟨⟨⟨h,rfl⟩,rfl⟩,u,v⟩
      obtain ⟨f,w,_,_,_,_,q⟩ := tk g z h
      rw [if_pos u] at q
      obtain ⟨i,s,r,t,_,_,eq⟩ := q.2.2.2
      have e : i=j := Fin.ext (r.trans v.symm)
      subst i
      rw [a _ _ _ t,sub_eq_iff_eq_add,add_comm (d.turnaround:ℝ)]
      exact_mod_cast eq
theorem validSlots (d : GInput p) (x : GPlan p) (h : Flights d x) : arrivalSynced d x :=
  fun n m f e => (used d x h n m f e).2.2.2.1

theorem forward (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (submitted p).feasible d (x,startClock x) := by
  dsimp only [submitted]
  simp only [prevTime,prevSum,flightSum,ticketCount]
  obtain ⟨start,sl,tk,seats,flight,park,plim⟩ := h
  have fl : Flights d x := ⟨start,sl⟩
  obtain ⟨a,b,c,e,j,g,k,l,m⟩ := fromGold d x fl
  have eq : Synced x (startClock x) := by
    intro n t f u
    simp [startClock,u]
  obtain ⟨r,s,t⟩ := (tickets d x _ eq).mpr tk
  refine ⟨a,b,c,e,j,g,k,l,m,r,s,t,fun n u => (seatIff d x tk n u).mpr (seats n u),?_,?_⟩
  · intro i j t
    simp only [jet d x (validSlots d x fl),← Nat.cast_sum]
    exact_mod_cast flight i j t
  · intro i t
    simp only [onGround d x (validSlots d x fl),← Int.cast_sum]
    exact ⟨fun n => by exact_mod_cast park n i t,by exact_mod_cast plim i t⟩

theorem fromCandidate (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (y : Clock p)
    (h : (submitted p).feasible d (x,y)) : (gold p).feasible d x := by
  dsimp only [submitted] at h
  simp only [prevTime,prevSum,flightSum,ticketCount] at h
  obtain ⟨a,b,c,e,j,g,k,l,m,r,s,t,seats,flight,park⟩ := h
  obtain ⟨fl,eq⟩ := toGold d hd x y ⟨a,b,c,e,j,g,k,l,m⟩
  have tk := (tickets d x y eq).mp ⟨r,s,t⟩
  refine ⟨fl.1,fl.2,tk,fun n u => (seatIff d x tk n u).mp (seats n u),?_,?_,?_⟩
  · intro i j t
    have u := flight i j t
    simp only [jet d x (validSlots d x fl),← Nat.cast_sum] at u
    exact_mod_cast u
  · intro n i t
    have u := (park i t).1 n
    simp only [onGround d x (validSlots d x fl)] at u
    exact_mod_cast u
  · intro i t
    have u := (park i t).2
    simp only [onGround d x (validSlots d x fl),← Int.cast_sum] at u
    exact_mod_cast u

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,startClock x),forward d x h,rfl,(cost d x _).symm⟩
  · intro d hd z h
    exact ⟨z.1,fromCandidate d hd z.1 z.2 h,rfl,cost d z.1 z.2⟩
end
#print axioms balanced
#print axioms slotBound
#print axioms cost
#print axioms seatIff
#print axioms fromGold
#print axioms toGold
#print axioms tickets
#print axioms forward
#print axioms fromCandidate
#print axioms fullClaim



#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check balanced
#check slotBound
#check cost
#check seatIff
#check fromGold
#check toGold
#check tickets
#check forward
#check fromCandidate
#check fullClaim
