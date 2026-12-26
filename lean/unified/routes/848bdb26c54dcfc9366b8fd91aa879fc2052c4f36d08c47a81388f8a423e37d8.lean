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
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
abbrev SequenceIndex (r : Route p) := Fin (2*r.roundTrips)
abbrev Stamp (r : Route p) := (k : SequenceIndex r) → Leg (r.trip k) → Nat
abbrev Marks (x : GPlan p) := (v : Truck p) → Stamp (x v)
abbrev Latest (p : GParam) := Fin p.goods → ℝ
def put (r : Route p) (s e : Stamp r) : Route p :=
  {r with trip := fun k => {r.trip k with chargeStart := s k, chargeEnd := e k}}
def tag (x : GPlan p) (s e : Marks x) : GPlan p := fun v => put (x v) (s v) (e v)
abbrev initial (r : Route p) (i : SequenceIndex r) (a : Leg (r.trip i)) : Prop := i.val=0 ∧ a.val=0
abbrev terminal (r : Route p) (i : SequenceIndex r) (a : Leg (r.trip i)) : Prop :=
  a.val+1=(r.trip i).extraLegs+1 ∧ i.val+1=2*r.roundTrips
def next (r : Route p) (i : SequenceIndex r) (a : Leg (r.trip i)) (j : SequenceIndex r) (b : Leg (r.trip j)) : Prop :=
  (j.val=i.val ∧ b.val=a.val+1) ∨
    (a.val+1=(r.trip i).extraLegs+1 ∧ j.val=i.val+1 ∧ b.val=0)
def aligned (r : Route p) (s t : Stamp r) :=
  (∀ i a, initial r i a → s i a=(r.trip i).depart a) ∧
  ∀ i a j b, next r i a j b → t i a=s j b
def push (r : Route p) (s : Stamp r) : Stamp r := fun i a =>
  if h : a.val < (r.trip i).extraLegs then s i ⟨a.val+1, Nat.succ_lt_succ h⟩
  else if e : i.val+1 < 2*r.roundTrips then s ⟨i.val+1,e⟩ 0 else 0
def pull (r : Route p) (t : Stamp r) : Stamp r := fun j b =>
  if h : 0 < b.val then t j ⟨b.val-1,lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  else if e : 0 < j.val then
    let i : SequenceIndex r := ⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    t i (Fin.last (r.trip i).extraLegs)
  else (r.trip j).depart b
theorem pushed (r : Route p) (s : Stamp r) (h : ∀ i a, initial r i a → s i a=(r.trip i).depart a) :
    aligned r s (push r s) := by
  refine ⟨h,?_⟩
  rintro i a j b (⟨ii,aa⟩|⟨aa,ii,bb⟩)
  · have u : j=i := Fin.ext ii
    subst j
    rw [push,dif_pos (show a.val < (r.trip i).extraLegs by omega)]
    exact congrArg (s i) (Fin.ext aa.symm)
  · have u : i.val+1 < 2*r.roundTrips := ii ▸ j.isLt
    rw [push,dif_neg (show ¬a.val < (r.trip i).extraLegs by omega),dif_pos u]
    have e : j=⟨i.val+1,u⟩ := Fin.ext ii
    subst j
    exact congrArg (s _) (Fin.ext bb.symm)
theorem pulled (r : Route p) (t : Stamp r) : aligned r (pull r t) t := by
  constructor
  · rintro i a ⟨e,h⟩
    simp [pull,e,h]
  · rintro i a j b (⟨ii,aa⟩|⟨aa,ii,bb⟩)
    · have u : j=i := Fin.ext ii
      subst j
      rw [pull,dif_pos (show 0 < b.val by omega)]
      exact congrArg (t i) (Fin.ext (by simp [aa]))
    · rw [pull,dif_neg (show ¬0 < b.val by omega),dif_pos (show 0 < j.val by omega)]
      let l : SequenceIndex r := ⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have u : i=l := Fin.ext (by simp [l,ii])
      have w : a = Fin.last (r.trip i).extraLegs := Fin.ext (Nat.succ.inj aa)
      rw [w]
      exact congrArg (fun k => t k (Fin.last (r.trip k).extraLegs)) u
def getS (x : GPlan p) : Marks x := fun v k => ((x v).trip k).chargeStart
def getE (x : GPlan p) : Marks x := fun v k => ((x v).trip k).chargeEnd
def read (x : GPlan p) : GPlan p :=
  tag x (fun v => pull (x v) (getS x v)) (fun v => pull (x v) (getE x v))
def write (x : GPlan p) : GPlan p :=
  tag x (fun v => push (x v) (getS x v)) (fun v => push (x v) (getE x v))
def effective (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := fun _ z => read z.1}
theorem unshift (r : Route p) (s t : Stamp r) (a : aligned r s t) : pull r t = s := by
  funext j b
  dsimp only [pull]
  split
  · next e =>
    exact a.2 _ _ _ _ (.inl ⟨rfl,by dsimp;omega⟩)
  · next e =>
    split
    · next u =>
      let i : SequenceIndex r := ⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      exact a.2 i (Fin.last _) j b (.inr ⟨rfl,by dsimp [i];omega,by omega⟩)
    · next u => exact (a.1 _ _ ⟨by omega,by omega⟩).symm
theorem rawRoundTrip (x : GPlan p) (d : GInput p) (h : (gold p).feasible d x) :
    read (write x) = x := by
  have a v : aligned (x v) (getS x v) (push (x v) (getS x v)) := by
    apply pushed
    rintro i j ⟨e,f⟩
    have u : j=0 := Fin.ext f
    subst j
    exact ((h.1 v).2.2.1 i e).2.2.1
  have b v : aligned (x v) (getE x v) (push (x v) (getE x v)) := by
    apply pushed
    rintro i j ⟨e,f⟩
    have u : j=0 := Fin.ext f
    subst j
    exact ((h.1 v).2.2.1 i e).2.2.2
  funext v
  change put (x v) (pull (x v) (push (x v) (getS x v))) (pull (x v) (push (x v) (getE x v))) = _
  rw [unshift _ _ _ (a v),unshift _ _ _ (b v)]
  rfl
theorem parity (n : Nat) : (∃ u : Nat, n=2*u) ↔ n%2=0 := by
  constructor
  · rintro ⟨u,rfl⟩;omega
  · intro h; exact ⟨n/2,by omega⟩
theorem energyUse (d : GInput p) (u : Trip p) (j : Leg u) :
    u.battery j - (if u.cargo=none then d.emptyEnergy (u.path j.castSucc) (u.path j.succ)
        else d.loadedEnergy (u.path j.castSucc) (u.path j.succ)) = remaining d u j := by
  cases e : u.cargo <;> simp [remaining,origin,destination,e]
def Ends (d : GInput p) (v : Truck p) (r : Route p) := ∀ k : SequenceIndex r,
  (r.trip k).path 0 = (if k.val%2=0 then d.depot v else d.port v) ∧
  (r.trip k).path (Fin.last ((r.trip k).extraLegs+1)) =
    (if k.val%2=0 then d.port v else d.depot v)
theorem adjacent (d : GInput p) (v : Truck p) (r : Route p) (e : Ends d v r)
    (i : SequenceIndex r) (a : Leg (r.trip i)) (j : SequenceIndex r) (b : Leg (r.trip j)) (g : next r i a j b) :
    destination (r.trip i) a = origin (r.trip j) b := by
  rcases g with ⟨m,n⟩|⟨m,n,q⟩
  · have u : j=i := Fin.ext m
    subst j
    exact congrArg (r.trip i).path (Fin.ext n.symm)
  · have u : a.succ=Fin.last ((r.trip i).extraLegs+1) := Fin.ext m
    have w : b.castSucc = 0 := Fin.ext q
    rw [destination,origin,u,w,(e i).2,(e j).1]
    split <;> split <;> first | rfl | omega
theorem routeCut (d : GInput p) (v : Truck p) (r : Route p)
    (tail : ∀ i a, terminal r i a → finish d (r.trip i) a ≤ d.horizon v)
    (step : ∀ i a j b,next r i a j b → finish d (r.trip i) a ≤ (r.trip j).depart b)
    (i : SequenceIndex r) (a : Leg (r.trip i)) : finish d (r.trip i) a ≤ d.horizon v := by
  by_cases e : a.val < (r.trip i).extraLegs
  · let b : Leg (r.trip i) := ⟨a.val+1,Nat.succ_lt_succ e⟩
    exact (step i a i b (.inl ⟨rfl,rfl⟩)).trans ((Nat.le_add_right _ _).trans
      (routeCut d v r tail step i b))
  by_cases h : i.val+1 < 2*r.roundTrips
  · let j : SequenceIndex r := ⟨i.val+1,h⟩
    exact (step i a j 0 (.inr ⟨by omega,rfl,rfl⟩)).trans ((Nat.le_add_right _ _).trans
      (routeCut d v r tail step j 0))
  exact tail i a ⟨by omega,by omega⟩
termination_by (2*r.roundTrips - i.val,(r.trip i).extraLegs-a.val)
decreasing_by
  · apply Prod.Lex.right
    change (r.trip i).extraLegs - (a.val + 1) < (r.trip i).extraLegs - a.val
    omega
  · apply Prod.Lex.left
    change 2*r.roundTrips - (i.val+1) < 2*r.roundTrips - i.val
    omega
theorem shifted {n : ℕ} (x y : Fin n → ℝ)
    (first : ∀ i : Fin n,i.val=0 → x i=0)
    (last : ∀ i : Fin n,i.val+1=n → y i=0)
    (step : ∀ i j : Fin n,j.val=i.val+1 → y i=x j) : (∑ i,x i) = ∑ i,y i := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc,first 0 rfl,last (Fin.last m) rfl,zero_add,add_zero]
    exact Finset.sum_congr rfl (fun i _ => (step i.castSucc i.succ rfl).symm)
theorem telescope (r : Route p) (x y : (i : SequenceIndex r) → Leg (r.trip i) → ℝ)
    (first : ∀ i a,initial r i a → x i a=0) (last : ∀ i a,terminal r i a → y i a=0)
    (step : ∀ i a j b,next r i a j b → y i a=x j b) :
    (∑ i,∑ a,x i a) = ∑ i,∑ a,y i a := by
  have q := shifted (fun i : SequenceIndex r => x i 0) (fun i => y i (Fin.last (r.trip i).extraLegs))
    (fun i g => first i _ ⟨g,rfl⟩) (fun i g => last i _ ⟨rfl,g⟩)
    (fun i j g => step i _ j _ (.inr ⟨rfl,g,rfl⟩))
  have part i : (∑ a,x i a) = (∑ a,y i a) - y i (Fin.last (r.trip i).extraLegs) + x i 0 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp only [fun j : Fin (r.trip i).extraLegs => step i j.castSucc i j.succ (.inl ⟨rfl,rfl⟩)]
    ring
  simp only [part,Finset.sum_add_distrib,Finset.sum_sub_distrib,← q,sub_add_cancel]
def Rules (d : GInput p) (v : Truck p) (r : Route p) (u w : Stamp r) :=
  2*r.roundTrips ≤ d.horizon v ∧ Ends d v r ∧
  (∀ k i j,i ≠ j → (r.trip k).path i ≠ (r.trip k).path j) ∧
  (∀ k a,d.road (origin (r.trip k) a) (destination (r.trip k) a) = true) ∧
  (∀ k c,(r.trip k).cargo=some c → (r.trip k).path 0=d.origin c ∧
      (r.trip k).path (Fin.last ((r.trip k).extraLegs+1))=d.destination c) ∧
  (∀ k a,(initial r k a → d.available v ≤ (r.trip k).depart a ∧ (r.trip k).battery a=d.initial v) ∧
    (terminal r k a → finish d (r.trip k) a ≤ d.horizon v)) ∧
  (∀ i a j b,next r i a j b → finish d (r.trip i) a ≤ u i a ∧ u i a ≤ w i a ∧ w i a ≤ (r.trip j).depart b) ∧
  (∀ i a j b,next r i a j b → (r.trip j).battery b = remaining d (r.trip i) a +
    d.power (destination (r.trip i) a) * ((w i a:ℝ) - (u i a:ℝ))) ∧
  (∀ k a, (0 ≤ (r.trip k).battery a ∧ (r.trip k).battery a ≤ d.battery v) ∧
    0 ≤ remaining d (r.trip k) a ∧ remaining d (r.trip k) a ≤ d.battery v)
theorem scheduled (d : GInput p) (v : Truck p) (r : Route p) (s e u w : Stamp r)
    (A : aligned r s u) (B : aligned r e w) :
    routeOk d v (put r s e) ↔ Rules d v r u w := by
  constructor
  · rintro ⟨cap,leg,start,join⟩
    have ends : Ends d v r := fun i => ⟨(leg i).1,(leg i).2.1⟩
    have path i a j b (n : next r i a j b) :
        follows d ((put r s e).trip j) b (finish d (r.trip i) a) (remaining d (r.trip i) a) := by
      rcases n with ⟨p0,q⟩|⟨p0,q,c⟩
      · have t : j=i := Fin.ext p0
        subst j
        exact (leg i).2.2.2.2.2 a b q.symm
      · have t : b=0 := Fin.ext c
        have h : a=Fin.last (r.trip i).extraLegs := Fin.ext (Nat.succ.inj p0)
        rw [t,h]
        exact join i j q.symm
    refine ⟨cap,ends,fun k _ _ a b => a ((leg k).2.2.1 b),
      fun k a => ((leg k).2.2.2.2.1 a).1,?_,?_,?_,?_,?_⟩
    · intro k c z
      have h := (leg k).2.2.2.1 c z
      exact ⟨(ends k).1.trans h.1.symm,(ends k).2.trans h.2.symm⟩
    · intro k a
      refine ⟨?_,fun _ => ((leg k).2.2.2.2.1 a).2.1⟩
      rintro ⟨m,n⟩
      have g : a=0 := Fin.ext n
      subst a
      exact ⟨(start k m).1,(start k m).2.1⟩
    · intro i a j b n
      rw [A.2 _ _ _ _ n,B.2 _ _ _ _ n]
      have g := path i a j b n
      exact ⟨g.1,g.2.1,g.2.2.1⟩
    · intro i a j b n
      rw [A.2 _ _ _ _ n,B.2 _ _ _ _ n,adjacent d v r ends _ _ _ _ n]
      exact (path i a j b n).2.2.2
    · intro k a
      have g := ((leg k).2.2.2.2.1 a).2.2
      exact ⟨⟨g.1,g.2.1⟩,g.2.2⟩
  · rintro ⟨cap,ends,inj,roads,cargo,start,time,recharge,batt⟩
    have path i a j b (n : next r i a j b) :
        follows d ((put r s e).trip j) b (finish d (r.trip i) a) (remaining d (r.trip i) a) := by
      have c := time i a j b n
      have f := recharge i a j b n
      rw [A.2 _ _ _ _ n,B.2 _ _ _ _ n] at c f
      rw [adjacent d v r ends _ _ _ _ n] at f
      exact ⟨c.1,c.2.1,c.2.2,f⟩
    have lim := routeCut d v r (fun i a => (start i a).2)
      (fun i a j b n => (time i a j b n).1.trans ((time i a j b n).2.1.trans (time i a j b n).2.2))
    refine ⟨cap,?_,?_,fun i j e => path i (Fin.last _) j 0 (.inr ⟨rfl,e.symm,rfl⟩)⟩
    · intro k
      refine ⟨(ends k).1,(ends k).2,fun {i j} g => by_contra (fun z => inj k i j z g),
        fun c z => ⟨(cargo k c z).1.symm.trans (ends k).1,(cargo k c z).2.symm.trans (ends k).2⟩,
        fun a => ⟨roads k a,lim k a,(batt k a).1.1,(batt k a).1.2,(batt k a).2⟩,
        fun i j e => path k i k j (.inl ⟨rfl,e.symm⟩)⟩
    · intro i g
      have a := (start i 0).1 ⟨g,rfl⟩
      exact ⟨a.1,a.2,A.1 i 0 ⟨g,rfl⟩,B.1 i 0 ⟨g,rfl⟩⟩
abbrev atSite (r : Route p) (u w : Stamp r) (n : Node p) (t : Nat) (i : SequenceIndex r) (a : Leg (r.trip i)) : Prop :=
  ¬ terminal r i a ∧ destination (r.trip i) a=n ∧ u i a ≤ t ∧ t<w i a

theorem count (d : GInput p) (v : Truck p) (r : Route p) (s e u w : Stamp r)
    (A : aligned r s u) (B : aligned r e w) (h : Ends d v r) (n : Node p) (t : Nat) :
    (charging (put r s e) n t:ℝ) =
    ∑ i,∑ a, if atSite r u w n t i a then (1:ℝ) else 0 := by
  dsimp only [charging,put]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply telescope r
  · intro i a g
    simp [A.1 i a g,B.1 i a g]
  · intro i a g
    simp [atSite,g]
  · intro i a j b g
    have z : ¬ terminal r i a := by
      rintro ⟨c,f⟩
      rcases g with ⟨m,o⟩|⟨_,l,_⟩
      · have q : j=i := Fin.ext m
        subst j
        omega
      · omega
    simp only [atSite,z,not_false_eq_true,true_and,adjacent d v r h i a j b g,A.2 _ _ _ _ g,B.2 _ _ _ _ g]
    rfl
def LoadOnce (x : GPlan p) := ∀ c:Cargo p,
  (∑ v,∑ k,if ((x v).trip k).cargo=some c then (1:Nat) else 0) = 1
def LastBound (d : GInput p) (x : GPlan p) (y : Latest p) := ∀ g,
  (∀ v k (i : Leg ((x v).trip k)) c,
    i.val+1=((x v).trip k).extraLegs+1 ∧ ((x v).trip k).cargo=some c ∧ d.cargoType c=g →
    (finish d ((x v).trip k) i:ℝ)-1 ≤ y g) ∧
  (∃ (v : Truck p) (k : SequenceIndex (x v)) (i : Leg ((x v).trip k)) (c:Cargo p),
    (i.val+1=((x v).trip k).extraLegs+1 ∧ ((x v).trip k).cargo=some c ∧ d.cargoType c=g) ∧
    y g=(finish d ((x v).trip k) i:ℝ)-1)
def finalTime (d : GInput p) (x : GPlan p) : Latest p := fun g => latestDelivery d x g
def contribution (d : GInput p) (x : GPlan p) (g : Fin p.goods) (v : Truck p) (k : SequenceIndex (x v)) :=
  let u := (x v).trip k
  match u.cargo with
  | some c => if d.cargoType c=g then finish d u (Fin.last u.extraLegs)-1 else 0
  | none => 0
theorem attained (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (cov : LoadOnce x)
    (g : Fin p.goods) : ∃ v k c, ((x v).trip k).cargo=some c ∧ d.cargoType c=g ∧
      latestDelivery d x g = finish d ((x v).trip k) (Fin.last ((x v).trip k).extraLegs)-1 := by
  obtain ⟨c,h⟩ := (hd.2.1 g).2
  have ex : ∃ v k,((x v).trip k).cargo=some c := by
    by_contra q
    push_neg at q
    have a := cov c
    simp [q] at a
  obtain ⟨v,k,a⟩ := ex
  let f := contribution d x g
  let best := fun t => Finset.univ.sup (f t)
  have top : latestDelivery d x g = Finset.univ.sup best := rfl
  by_cases zero : latestDelivery d x g = 0
  · refine ⟨v,k,c,a,h,?_⟩
    have u : f v k ≤ latestDelivery d x g :=
      (Finset.le_sup (s := Finset.univ) (f := f v) (Finset.mem_univ k)).trans
        (Finset.le_sup (s := Finset.univ) (f := best) (Finset.mem_univ v))
    simp only [f,contribution,a,h,if_true] at u
    exact le_antisymm (by rw [zero];exact Nat.zero_le _) u
  have pos : 0 < latestDelivery d x g := Nat.pos_of_ne_zero zero
  rw [top] at pos
  obtain ⟨w,_,b⟩ := Finset.exists_mem_eq_sup (s:=Finset.univ) ⟨v,Finset.mem_univ _⟩ best
  have nn : (Finset.univ:Finset (SequenceIndex (x w))).Nonempty := by
    by_contra z
    rw [b] at pos
    simp [best,Finset.not_nonempty_iff_eq_empty.mp z] at pos
  obtain ⟨j,_,r⟩ := Finset.exists_mem_eq_sup Finset.univ nn (f w)
  have e : latestDelivery d x g = contribution d x g w j := top.trans (b.trans r)
  cases z : ((x w).trip j).cargo with
  | none => simp [contribution,z] at e; exact False.elim (zero e)
  | some t =>
    by_cases q : d.cargoType t=g
    · exact ⟨w,j,t,z,q,by simpa [contribution,z,q] using e⟩
    · simp [contribution,z,q] at e; exact False.elim (zero e)
theorem maxOk (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (cov : LoadOnce x)
    (road : ∀ v k a,d.road (origin ((x v).trip k) a) (destination ((x v).trip k) a)=true) :
    LastBound d x (finalTime d x) := by
  have cast v k a : ((finish d ((x v).trip k) a-1:Nat):ℝ)=(finish d ((x v).trip k) a:ℝ)-1 := by
    have u := (hd.2.2.2 _ _ (road v k a)).1
    rw [Nat.cast_sub (by unfold finish;omega),Nat.cast_one]
  intro g
  constructor
  · rintro v k i c ⟨a,e,b⟩
    have li : i=Fin.last ((x v).trip k).extraLegs := Fin.ext (Nat.succ.inj a)
    subst i
    let f := contribution d x g
    have u : f v k ≤ latestDelivery d x g :=
      (Finset.le_sup (s := Finset.univ) (f := f v) (Finset.mem_univ k)).trans
        (Finset.le_sup (s := Finset.univ) (f := fun t => Finset.univ.sup (f t)) (Finset.mem_univ v))
    simp only [f,contribution,e,b,if_true] at u
    rw [← cast,finalTime]
    exact_mod_cast u
  · obtain ⟨v,k,c,e,a,b⟩ := attained d hd x cov g
    exact ⟨v,k,Fin.last _,c,⟨rfl,e,a⟩,by rw [finalTime,b,cast]⟩
theorem unique (d : GInput p) (x : GPlan p) (y z : Latest p)
    (h : LastBound d x y) (q : LastBound d x z) : y=z := by
  funext g
  obtain ⟨v,k,i,c,a,b⟩ := (h g).2
  obtain ⟨w,l,j,m,r,s⟩ := (q g).2
  exact le_antisymm (b.trans_le ((q g).1 v k i c a)) (s.trans_le ((h g).1 w l j m r))
theorem labor (d : GInput p) (r : Route p) :
    laborTime d r =
      ∑ i,∑ a, ((if terminal r i a then (finish d (r.trip i) a:ℝ)-1 else 0) -
                (if initial r i a then ((r.trip i).depart a:ℝ) else 0)) := by
  unfold laborTime
  split
  · next h =>
    let first : SequenceIndex r := ⟨0,h⟩
    let last : SequenceIndex r := ⟨2*r.roundTrips-1,Nat.sub_lt h Nat.zero_lt_one⟩
    have f (i : SequenceIndex r) (a : Leg (r.trip i)) :
        initial r i a ↔ i=first ∧ a=0 := by
      simp only [initial,first,Fin.ext_iff,Fin.val_zero]
    have l (i : SequenceIndex r) (a : Leg (r.trip i)) :
        terminal r i a ↔ i=last ∧ a=Fin.last (r.trip i).extraLegs := by
      simp only [terminal,last,Fin.ext_iff,Fin.val_last]
      omega
    simp only [Finset.sum_sub_distrib,f,l,ite_and]
    have g (i : SequenceIndex r) (b : Prop) [Decidable b] (z : Leg (r.trip i) → ℝ) :
        (∑ j,if b then z j else 0) = if b then ∑ j,z j else 0 := by
      by_cases e : b <;> simp [e]
    simp [g,first,last]
  · next h =>
    have e : (Finset.univ : Finset (SequenceIndex r))=∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro i _
      exact h (Nat.zero_lt_of_lt i.isLt)
    rw [e,Finset.sum_empty]
theorem bill (d : GInput p) (v : Truck p) (r : Route p) (s e u w : Stamp r)
    (A : aligned r s u) (B : aligned r e w) (h : Ends d v r) :
    (∑ n,∑ t : Fin (d.horizon v),d.price n t.val * charging (put r s e) n t.val) =
    ∑ i, ∑ a, ∑ n, ∑ t : Fin (d.horizon v),
        if atSite r u w n t.val i a then d.price n t.val else 0 := by
  have perm {A B : Type} [Fintype A] [Fintype B] (f : A → B → (i : SequenceIndex r) → Leg (r.trip i) → ℝ) :
      (∑ n,∑ t,∑ i,∑ j, f n t i j) = ∑ i,∑ j,∑ n,∑ t, f n t i j := by
    calc
      _ = ∑ n,∑ i,∑ t,∑ j,f n t i j := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ i,∑ n,∑ t,∑ j,f n t i j := Finset.sum_comm
      _ = ∑ i,∑ j,∑ n,∑ t,f n t i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm (f := fun j n => ∑ t,f n t i j)]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  simp only [count d v r s e u w A B h,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  exact perm (fun (n : Node p) (t : Fin (d.horizon v)) i a => if atSite r u w n t.val i a then d.price n t.val else 0)
theorem cover (x : GPlan p) (c : Cargo p) :
    ((∑ v,∑ k,if ((x v).trip k).cargo=some c then (1:ℝ) else 0) = 1) ↔
      ((∑ v,∑ k,if ((x v).trip k).cargo=some c then (1:Nat) else 0) = 1) := by
  have a z : ((z:Nat):ℝ)=1 ↔ z=1 := by norm_cast
  simpa using a (∑ v,∑ k,if ((x v).trip k).cargo=some c then 1 else 0)
theorem timeEq (a b c : Nat) :
    ((a:ℝ)+(b:ℝ)-1 ≤ (c:ℝ)-1) ↔ a+b ≤ c := by rw [sub_le_sub_iff_right];norm_cast
theorem timeEq' (a b c : Nat) :
    ((a:ℝ)+(b:ℝ)-1+1 ≤ (c:ℝ)) ↔ a+b ≤ c := by rw [sub_add_cancel];norm_cast
theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (s e u w : Marks x) (A : ∀ v, aligned (x v) (s v) (u v)) (B : ∀ v, aligned (x v) (e v) (w v))
    (y : Latest p) :
    (submitted p).feasible d (tag x u w,y) ↔
      (gold p).feasible d (tag x s e) ∧ y=finalTime d x := by
  dsimp only [submitted,tag,put]
  simp only [parity,timeEq,timeEq',energyUse,cover]
  constructor
  · rintro ⟨round,ends,inj,road,cargo,cov,edge,time,cap,drive,batt,latest⟩
    have info v := (scheduled d v (x v) _ _ _ _ (A v) (B v)).mpr
      ⟨round v,ends v,inj v,road v,cargo v,edge v,time v,drive v,batt v⟩
    have ok := maxOk d hd x cov road
    refine ⟨⟨info,cov,?_⟩,unique d x y _ ?_ ok⟩
    · intro n t
      have i : (∑ v,(charging (put (x v) (s v) (e v)) n t:ℝ)) ≤ (d.sockets n:ℝ) := by
        simp only [fun v => count d v (x v) _ _ _ _ (A v) (B v) (ends v) n t]
        exact cap n t
      exact_mod_cast i
    · dsimp only [LastBound,finish,origin,destination]
      simpa only [Nat.cast_add] using latest
  · rintro ⟨⟨info,cov,cap⟩,rfl⟩
    have g v := (scheduled d v (x v) _ _ _ _ (A v) (B v)).mp (info v)
    have ok := maxOk d hd x cov (fun v => (g v).2.2.2.1)
    refine ⟨fun v => (g v).1,fun v => (g v).2.1,fun v => (g v).2.2.1,
       fun v => (g v).2.2.2.1,fun v => (g v).2.2.2.2.1,cov,
       fun v => (g v).2.2.2.2.2.1,fun v => (g v).2.2.2.2.2.2.1,?_,
       fun v => (g v).2.2.2.2.2.2.2.1,fun v => (g v).2.2.2.2.2.2.2.2,?_⟩
    · intro n t
      have i : (∑ v,(charging (put (x v) (s v) (e v)) n t:ℝ)) ≤ (d.sockets n:ℝ) := by
        exact_mod_cast cap n t
      simp only [fun v => count d v (x v) _ _ _ _ (A v) (B v) (g v).2.1 n t] at i
      exact i
    · dsimp only [LastBound,finish,origin,destination] at ok
      simpa only [Nat.cast_add] using ok
theorem cost (d : GInput p) (x : GPlan p)
    (s e u w : Marks x) (A : ∀ v, aligned (x v) (s v) (u v)) (B : ∀ v, aligned (x v) (e v) (w v))
    (h : (gold p).feasible d (tag x s e)) :
    (gold p).value d (tag x s e) = (submitted p).value d (tag x u w,finalTime d x) := by
  have z v := ((scheduled d v (x v) _ _ _ _ (A v) (B v)).mp (h.1 v)).2.1
  dsimp only [gold,model,submitted,tag]
  simp only [fun v => bill d v (x v) _ _ _ _ (A v) (B v) (z v),labor,finish,Nat.cast_add,
    max_comm (0:ℝ)]
  rfl
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have a v : aligned (x v) (getS x v) (push (x v) (getS x v)) := by
      apply pushed
      rintro i j ⟨e,f⟩
      have u : j=0 := Fin.ext f
      subst j
      exact ((h.1 v).2.2.1 i e).2.2.1
    have b v : aligned (x v) (getE x v) (push (x v) (getE x v)) := by
      apply pushed
      rintro i j ⟨e,f⟩
      have u : j=0 := Fin.ext f
      subst j
      exact ((h.1 v).2.2.1 i e).2.2.2
    let u := fun v => push (x v) (getS x v)
    let w := fun v => push (x v) (getE x v)
    exact ⟨(write x,finalTime d x),
      (same d hd x (getS x) (getE x) u w a b _).mpr ⟨h,rfl⟩,
      rawRoundTrip x d h,(cost d x (getS x) (getE x) u w a b h).symm⟩
  · intro d hd z h
    obtain ⟨x,y⟩ := z
    let s := fun v => pull (x v) (getS x v)
    let e := fun v => pull (x v) (getE x v)
    have a v := pulled (x v) (getS x v)
    have b v := pulled (x v) (getE x v)
    obtain ⟨g,rfl⟩ := (same d hd x s e (getS x) (getE x) a b y).mp h
    exact ⟨read x,g,rfl,cost d x s e (getS x) (getE x) a b g⟩
end
#print axioms rawRoundTrip
#print axioms routeCut
#print axioms telescope
#print axioms scheduled
#print axioms count
#print axioms attained
#print axioms maxOk
#print axioms labor
#print axioms bill
#print axioms same
#print axioms cost
#print axioms fullClaim


#check fullClaim

#check rawRoundTrip
#check routeCut
#check telescope
#check scheduled
#check count
#check attained
#check maxOk
#check labor
#check bill
#check same
#check cost
#check fullClaim
