open WholeReference
open scoped BigOperators
namespace Catch92
def trains (s : Table) : Finset Train :=
  Finset.univ.biUnion fun r : Bool => (Finset.range (s r).length).image (fun k => (r,k))
def job (s : Table) (t : Train) : Service := (s t.1).getD t.2 default
def path (s : Table) (t : Train) : List Nat :=
  let down := (List.range 10).reverse
  let up := (List.range 6).map (fun j => j+10)
  match (job s t).phase with
  | .initial => if t.1 then up else down
  | .loop => if t.1 then up.reverse++up else down.reverse++down
  | .regular => if t.1 then List.range 16 else (List.range 16).reverse
def control (s : Table) (t : Train) : Nat :=
  match (job s t).phase with
  | .initial => 0
  | .loop => if t.1 then 6 else 10
  | .regular => if t.1 then 10 else 6
def events (s : Table) : Finset Event :=
  (trains s).biUnion fun t => (Finset.range (path s t).length).image (fun j => (t,j))
def site (s : Table) (t : Train) (j : Nat) := (path s t).getD j 0
def leg (a b : Nat) : Fin 15 := ⟨min 14 (min a b), by omega⟩
def travel {p : Parameter} (d : Input p) (s : Table) (t : Train) (j : Nat) : ℝ :=
  let a := site s t j
  let b := site s t (j+1)
  if a=b then 205 else d.running (decide (a<b)) (leg a b)+25
def time {p : Parameter} (d : Input p) (s : Table) (e : Event) : ℝ :=
  (job s e.1).eta - (∑ l ∈ Finset.range (control s e.1), travel d s e.1 l) +
  ∑ l ∈ Finset.range e.2, travel d s e.1 l
def direction (s : Table) (e : Event) :=
  if (job s e.1).phase = .loop ∧ e.2 < control s e.1 then !e.1.1 else e.1.1
def refTable {p : Parameter} (d : Input p) : Table :=
  fun r => (d.referenceEta r).map (fun eta => ⟨.regular,eta,0,0⟩)
def idStation (v : Nat) : Station := ⟨min 15 v,by omega⟩
def samePlatform (s : Table) (e f : Event) :=
  direction s e = direction s f ∧ site s e.1 e.2 = site s f.1 f.2
def recent {α : Type} (test : α → Prop) (atTime : α → ℝ) : Option α :=
  if h : ∃ a, test a ∧ ∀ b, test b → atTime b ≤ atTime a then some (Classical.choose h) else none
def prev {p : Parameter} (d : Input p) (s : Table) (start : ℝ) (e : Event) : Option Event :=
  recent (fun f => f ∈ events s ∧ samePlatform s e f ∧ start ≤ time d s f ∧ time d s f < time d s e) (time d s)
def crosses (o v : Station) : Bool := (o.val < 10) != (v.val < 10)
-- Moments of piecewise-constant OD arrivals on [a,b]. With weight=true use
-- (b-u) as the weight, giving the exact queue-area contribution.
def inflow {p : Parameter} (d : Input p) (normal weight : Bool) (r : Bool)
    (o v : Station) (a b : ℝ) : ℝ :=
  let slice := fun (l h : ℝ) => if l<h then
      (if weight then (h-l)*(b-(l+h)/2) else h-l) else 0
  ∑ n : Fin d.minutes,
    let lo := max a (60*(n.val : ℝ))
    let hi := min b (60*(n.val+1 : ℝ))
    let diverted := if !normal && crosses o v then
      slice (max lo d.interruption) (min hi (d.interruption+d.duration)) else 0
    d.normalOD n r o v/60*(slice lo hi-diverted)
def waiting {p : Parameter} (d : Input p) (s : Table) (tr : Trace)
    (start : ℝ) (initial : Bool → Station → Station → ℝ) (normal area : Bool) (e : Event) (v : Station) : ℝ :=
  let r := direction s e
  let o := idStation (site s e.1 e.2)
  let pr := prev d s start e
  let a := (pr.map (time d s)).getD start
  let b := time d s e
  let left := (pr.map (fun f => tr.left f v)).getD (initial r o v)
  (if area then (b-a)*left else left)+inflow d normal area r o v a b
def reachable (s : Table) (e : Event) (v : Station) : Prop :=
  let o := site s e.1 e.2
  (if direction s e then o<v.val else v.val<o) ∧
  (∃ j, e.2<j ∧ j<(path s e.1).length ∧ site s e.1 j=v.val) ∧
  ((job s e.1).phase = .loop → (v.val<10 ↔ o<10))
def carried {p : Parameter} (d : Input p) (s : Table) (tr : Trace) (start : ℝ) (e : Event) (v : Station) : ℝ :=
  if e.2=0 ∨ v.val=site s e.1 e.2 ∨ time d s (e.1,e.2-1)<start then 0
  else tr.onboard (e.1,e.2-1) v
def replay {p : Parameter} (d : Input p) (s : Table) (tr : Trace) (start : ℝ)
    (initial : Bool → Station → Station → ℝ) (normal : Bool) : Prop :=
  ∀ e ∈ events s, start ≤ time d s e →
    let before := waiting d s tr start initial normal false e
    let aboard := carried d s tr start e
    let count := ∑ v, if reachable s e v then before v else 0
    let share := if 0<count then min 1 ((d.capacity-∑ v, aboard v)/count) else 0
    (0 ≤ ∑ v, tr.onboard e v) ∧ (∑ v, tr.onboard e v) ≤ d.capacity ∧
    ∀ v, let boarding := if reachable s e v then share*before v else 0
         tr.left e v = before v-boarding ∧ 0 ≤ tr.left e v ∧
         tr.onboard e v = aboard v+boarding ∧ 0 ≤ tr.onboard e v
def initialQueues {p : Parameter} (d : Input p) (tr : Trace)
    (r : Bool) (o v : Station) : ℝ :=
  let s := refTable d
  let prevEvent := recent (fun f => f ∈ events s ∧ direction s f=r ∧ site s f.1 f.2=o.val ∧
                            0 ≤ time d s f ∧ time d s f ≤ d.interruption) (time d s)
  (prevEvent.map (fun f => tr.left f v)).getD 0 +
    inflow d true false r o v ((prevEvent.map (time d s)).getD 0) d.interruption

def rules {p : Parameter} (d : Input p) (s : Table) : Prop :=
  (∀ r, (d.earliest r).length < (s r).length) ∧
  (∀ t ∈ trains s, let a := job s t
    let bars := d.earliest t.1
    let previous := if t.2=0 then d.interruption-100 else (job s (t.1,t.2-1)).eta
    a.eta=previous+a.headway ∧ (∃ n : Fin 9, a.headway = 100+50*(n.val : ℝ)) ∧
    (if t.2<bars.length then
       a.phase = .initial ∧ a.car=d.disruptedCar t.1 t.2 ∧ a.eta ≥ bars.getD t.2 0 +205 ∧
       (0<t.2 → a.eta ≥ bars.getD (t.2-1) 0+385) ∧
       a.eta ≤ bars.getD (bars.length-1) 0+705-100*((bars.length-t.2 : Nat) : ℝ)
     else if a.eta-205<d.interruption+d.duration then a.phase = .loop ∧ 180 ≤ a.headway
     else a.phase = .regular)) ∧
  (∀ t ∈ trains s, ∀ u ∈ trains s, t.1=u.1 → t.2<u.2 →
    (job s t).phase ≠ .regular → (job s u).phase ≠ .regular → (job s t).eta-25 ≤ (job s u).eta-205) ∧
  (∀ e ∈ events s, d.interruption ≤ time d s e ∧
    (e.2+1 < (path s e.1).length → min (site s e.1 e.2) (site s e.1 (e.2+1)) = 9 →
      max (site s e.1 e.2) (site s e.1 (e.2+1)) = 10 → d.interruption+d.duration ≤ time d s e)) ∧
  ∀ e ∈ events s, ∀ f ∈ events s, e ≠ f → samePlatform s e f → 100 ≤ |time d s e-time d s f|

def finish (s : Table) (t : Train) := (t,(path s t).length-1)
def vehicle {p : Parameter} (d : Input p) (s : Table) (rank : Train → Nat) : Prop :=
  (∀ t ∈ trains s, ∀ u ∈ trains s, t ≠ u → rank t ≠ rank u) ∧
  (∀ t ∈ trains s, ∀ u ∈ trains s, time d s (t,0)<time d s (u,0) → rank t<rank u) ∧
  ∀ t ∈ trains s,
    let previous := fun (c : Car) => recent (fun u => u ∈ trains s ∧ rank u < rank t ∧ (job s u).car=c)
                                              (fun u => (rank u : ℝ))
    let location := fun c => ((previous c).map (fun u => site s u (finish s u).2)).getD (d.initialLocation c)
    let ready := fun c => ((previous c).map (fun u => time d s (finish s u)+d.preparation (decide (0<site s u (finish s u).2)))).getD (d.available c)
    let car := (job s t).car
    location car=site s t 0 ∧ ready car ≤ time d s (t,0) ∧
    ((job s t).phase ≠ .initial → ∀ c, location c = site s t 0 → ready car ≤ ready c)
def terminal {p : Parameter} (d : Input p) (s : Table) (tr base : Trace) : Prop :=
  (∀ t ∈ trains s, ∀ v, tr.onboard (finish s t) v=0) ∧
  ∀ r : Bool, let t := (r,(s r).length-1)
    (job s t).phase = .regular ∧ ∃ j, j < (d.referenceEta r).length ∧
      (job s t).eta = (d.referenceEta r).getD j 0 ∧
      ∀ l, l < (path s t).length → (∑ v, tr.left (t,l) v) ≤ ∑ v, base.left ((r,j),l) v

def sample (n : Nat) := (List.range n).map (fun i : Nat => (400 : ℝ) + 600*i)
def d : GInput () :=
  ⟨0,170,fun _ => [],fun _ _ => 0,fun c => if c = 0 then 0 else if c = 1 then 15 else 3,
    fun _ => 0, fun _ _ => 10,fun _ => 60,fun r => sample (if r then 180 else 171),
    1,fun _ _ _ _ => 0,500,fun _ => 1,fun _ => 1,1,1,1,1,1,1,1⟩
def car (r : Bool) : Car := if r then 0 else 1
def svc (r : Bool) : Service := ⟨.regular,400,500,car r⟩
def s : Table := fun r => [svc r]
def zero : Trace := ⟨fun _ _ => 0,fun _ _ => 0⟩
def rank : Train → Nat := fun t => if t.1 then 0 else 1
def run : Run () := ⟨⟨s⟩,rank,zero,zero⟩

set_option maxHeartbeats 5000000
theorem sorted (n : Nat) : (sample n).Pairwise (· < ·) := by
  rw [sample,List.pairwise_map]
  have h : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range n
  apply h.imp
  intro a b hab
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) (by norm_num : (0:ℝ)<600)) _
theorem valid : (gold ()).accepts d := by
  refine ⟨le_rfl, by norm_num [d],by norm_num [d],by simp [d,sample],by simp [d,sample],
    fun r => ⟨sorted _,by norm_num [d]⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i; norm_num [d]
  · intro c; simp only [d]; split <;> first | decide | (split <;> decide)
  · simp [d]
  · simp [d]
  · simp [d]
  · simp [d]
theorem train (t : Train) : t ∈ trains s ↔ t.2 = 0 := by
  rcases t with ⟨r,k⟩
  cases r <;> simp [trains,s,Nat.lt_one_iff]
theorem jobEq (r : Bool) : job s (r,0) = svc r := rfl
theorem len (r : Bool) : (path s (r,0)).length = 16 := by cases r <;> rfl
theorem event (r : Bool) (k j : Nat) : ((r,k),j) ∈ events s ↔ k = 0 ∧ j < 16 := by
  simp only [events, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, train]
  constructor
  · rintro ⟨t,h,i,h',rfl,rfl⟩
    simp only at h
    subst k
    exact ⟨rfl,by simpa [len] using h'⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(r,0),rfl,j,by simpa [len] using h,rfl,rfl⟩
theorem positions (r : Bool) (j : Nat) (hj : j < 16) :
    site s (r,0) j = if r then j else 15-j := by
  have h : ∀ b : Bool, ∀ i : Fin 16, site s (b,0) i.val = if b then i.val else 15-i.val := by decide
  exact h r ⟨j,hj⟩
theorem legEq (r : Bool) (l : Nat) (hl : l < 15) : travel d s (r,0) l = 35 := by
  have ne : site s (r,0) l ≠ site s (r,0) (l+1) := by
    rw [positions r l (by omega),positions r (l+1) (by omega)]
    split <;> omega
  unfold travel
  simp only [ne,ite_false]
  norm_num [d]
theorem clock (r : Bool) (j : Nat) (h : j < 16) :
    time d s ((r,0),j) = (if r then 50 else 190) + (j:ℝ)*35 := by
  have sm (n : Nat) (hn : n ≤ 15) : (∑ l ∈ Finset.range n, travel d s (r,0) l) = (n:ℝ)*35 := by
    calc
      _ = ∑ _l ∈ Finset.range n, (35:ℝ) := Finset.sum_congr rfl (fun l hl => legEq r l (by have := Finset.mem_range.mp hl; omega))
      _ = _ := by simp
  have c : control s (r,0) = if r then 10 else 6 := by cases r <;> rfl
  unfold time
  simp only [c,jobEq,sm j (by omega)]
  cases r <;> norm_num [sm 6 (by decide), sm 10 (by decide),svc]
theorem allowed : rules d s := by
  refine ⟨by simp [d,s],?_,?_,?_,?_⟩
  · rintro ⟨r,k⟩ ht
    have h : k=0 := (train _).mp ht
    subst k
    dsimp only [jobEq,svc,d]
    refine ⟨by norm_num,⟨⟨8,by decide⟩,by norm_num⟩,by norm_num⟩
  · rintro ⟨r,k⟩ ht ⟨q,m⟩ hu _ h
    have h1 : k=0 := (train _).mp ht
    have h2 : m=0 := (train _).mp hu
    change k<m at h
    omega
  · rintro ⟨⟨r,k⟩,j⟩ h
    obtain ⟨rfl,hj⟩ := (event _ _ _).mp h
    rw [clock _ _ hj]
    constructor
    · change (0:ℝ) ≤ _
      split <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
    · intro a b c
      change j+1 < (path s (r,0)).length at a
      rw [len] at a
      simp only [positions r j hj,positions r (j+1) a] at b c
      change (0:ℝ)+170 ≤ _
      split
      · next hr =>
        simp [hr] at b c
        have left : (9:ℝ) ≤ j := by exact_mod_cast (show 9 ≤ j by omega)
        linarith
      · linarith [Nat.cast_nonneg (α:=ℝ) j]
  · rintro ⟨⟨r,k⟩,j⟩ h ⟨⟨q,m⟩,l⟩ h' n ⟨e,t⟩
    obtain ⟨rfl,hj⟩ := (event _ _ _).mp h
    obtain ⟨rfl,hl⟩ := (event _ _ _).mp h'
    have eq : r = q := e
    subst q
    simp only [positions r j hj,positions r l hl] at t
    have : j=l := by split at t <;> omega
    exact (n (by rw [this])).elim

theorem replayZero (table : Table) (t : ℝ) (normal : Bool) :
    replay d table zero t (fun _ _ _ => 0) normal := by
  intro e he ht
  have w (v : Station) : waiting d table zero t (fun _ _ _ => 0) normal false e v = 0 := by
    unfold waiting
    cases prev d table t e <;> simp [zero,inflow,d]
  have c (v : Station) : carried d table zero t e v = 0 := by simp [carried,zero]
  simp only [w,c,mul_zero,Finset.sum_const_zero,ite_self,sub_zero,add_zero,le_refl]
  norm_num [d,zero]
theorem queues : initialQueues d zero = fun _ _ _ => 0 := by
  funext r o v
  have nil (a : Option Event) : (a.map (fun f => zero.left f v)).getD 0 = 0 := by cases a <;> rfl
  unfold initialQueues
  simp only [nil]
  simp [inflow,d]
theorem ends : terminal d s zero zero := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro r
  refine ⟨rfl,0,by cases r <;> simp [d,sample],?_,fun _ _ => le_rfl⟩
  cases r <;> change (400:ℝ) = 400 + 600*((0:Nat):ℝ) <;> norm_num
theorem fleet : vehicle d s rank := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨r,i⟩ h ⟨q,j⟩ h'
    have hi : i=0 := (train _).mp h
    have hj : j=0 := (train _).mp h'
    subst i; subst j
    cases r <;> cases q <;> decide
  · rintro ⟨r,i⟩ h ⟨q,j⟩ h'
    have hi : i=0 := (train _).mp h
    have hj : j=0 := (train _).mp h'
    subst i; subst j
    rw [clock r 0 (by decide),clock q 0 (by decide)]
    cases r <;> cases q <;> norm_num [rank]
  · rintro ⟨r,i⟩ h
    have hi : i=0 := (train _).mp h
    subst i
    let older := fun c => recent (fun u => u ∈ trains s ∧ rank u < rank (r,0) ∧ (job s u).car=c)
                    (fun u => (rank u : ℝ))
    have noneHere : older (car r) = none := by
      dsimp only [older,recent]
      split
      · next e =>
        obtain ⟨⟨q,j⟩,⟨ht,lt,eq⟩,_⟩ := e
        have hj : j=0 := (train _).mp ht
        subst j
        have e' : car q = car r := eq
        have e'' : q=r := by revert e'; cases q <;> cases r <;> decide
        subst q; exact (lt_irrefl _ lt).elim
      · rfl
    have ready (c : Car) : 0 ≤ ((older c).map (fun u => time d s (finish s u)+d.preparation (decide (0<site s u (finish s u).2)))).getD (d.available c) := by
      dsimp only [older,recent]
      split
      · next hh =>
        have h' := Classical.choose_spec hh
        let u := Classical.choose hh
        have hu : u ∈ trains s := h'.1.1
        have he : finish s u ∈ events s := by
          rcases u with ⟨z,j⟩
          have hj : j=0 := (train _).mp hu
          subst j
          rw [finish,event,len]
          decide
        have q := (allowed.2.2.2.1 _ he).1
        exact add_nonneg q (valid.2.2.2.2.2.1 _).2
      · exact le_rfl
    dsimp only [jobEq,svc]
    simp only [show recent (fun u => u ∈ trains s ∧ rank u < rank (r,0) ∧ (job s u).car=car r)
          (fun u => (rank u : ℝ)) = none from noneHere,Option.map_none,Option.getD_none]
    refine ⟨?_,?_,fun _ c _ => ready c⟩
    · cases r <;> rfl
    · rw [clock r 0 (by decide)]
      cases r <;> norm_num [d]
theorem combine (p : GParam) (w : GInput p) (x : Run p)
    (a : rules w x.plan.timetable) (b : vehicle w x.plan.timetable x.rank)
    (c : replay w (refTable w) x.normal 0 (fun _ _ _ => 0) true)
    (h : replay w x.plan.timetable x.actual w.interruption (initialQueues w x.normal) false)
    (e : terminal w x.plan.timetable x.actual x.normal) :
    (gold p).feasible w x := ⟨a,b,c,h,e⟩
theorem feasible : (gold ()).feasible d run := by
  have actual : replay d s zero d.interruption (initialQueues d zero) false := by
    rw [queues]
    exact replayZero _ _ _
  exact combine () d run allowed fleet (replayZero _ _ _) actual ends
theorem impossible (x : (submitted ()).Raw d) (hx : (submitted ()).feasible d x)
    (ob : (submitted ()).observe d x = (gold ()).observe d run) : False := by
  have sz : x.1.timetable true = [svc true] := congrArg (fun p : GPlan () => p.timetable true) ob
  have hk : 0 < (x.1.timetable true).length := by rw [sz]; decide
  have job0 : x.2.1 true 0 = svc true := by
    have h := (hx.1 true).1 ⟨0,hk⟩
    have one (l : List Service) (a : 0 < l.length) (b : l = [svc true]) : l.get ⟨0,a⟩ = svc true := by subst l; rfl
    exact h.trans (one _ hk sz)
  have hp : (x.2.1 true 0).phase = Phase.regular := by rw [job0];rfl
  let t := fun i => (x.2.2.1 true true 0 i).2.2.1
  have start : (170:ℝ) ≤ t 0 := by
    have q := (hx.2.2.2.2.2.2.2.2.1 true 0 hk).2 hp
    change (0:ℝ) + 170 ≤ t 0 at q
    simpa using q
  have anchor : t 10 = (400:ℝ) := by
    have q := hx.2.2.2.2.2.2.1 true true 0 (by simpa using hk)
    rw [job0] at q
    simpa only [svc,ne_eq,not_true_eq_false,and_false,ite_false,ite_true,t] using q
  have gap (i : Nat) (hi : i < 10) : t i + 25 ≤ t (i+1) := by
    have q := (hx.2.2.2.2.2.2.2.1 true true 0 i ⟨by simpa using hk, by simp [hp];omega⟩).1
    apply le_trans _ (le_of_eq q.symm)
    apply le_add_of_nonneg_right
    split
    · norm_num
    · apply Finset.sum_nonneg
      intro v _
      split <;> norm_num [d]
  have lower (i : Nat) (hi : i ≤ 10) : 170 + (i:ℝ) * 25 ≤ t i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have prev := ih (by omega)
      have more := gap i (by omega)
      push_cast
      linarith
  have bound := lower 10 le_rfl
  rw [anchor] at bound
  norm_num at bound

end Catch92
open Catch92
theorem fullClaim : ¬ (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  intro all
  apply PlanGraph.refOnly (a:=gold ()) (b:=submitted ()) d run valid feasible _ (all ())
  rintro ⟨x,h,ob,_⟩
  exact impossible x h ob
end
#print axioms Catch92.valid
#print axioms Catch92.feasible
#print axioms Catch92.impossible
#print axioms fullClaim
