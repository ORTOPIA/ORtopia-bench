import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section
open Classical
namespace Search494
abbrev p : Parameter := ⟨1,1,1,2⟩
def depotCustomer : Point p := fun _ => 0
def a : Allocation p := fun _ => depotCustomer
def task : WholeReference.Task p := (depotCustomer,0)
def divide (v : Record p → Set ℝ) (_ : ℝ) : List Window :=
  if (1:ℝ) ∈ v 0 then [(1,2)] else []
def d : Input p where
  owner := fun _ => 0
  home := a
  radius := fun _ => 2
  serviceRadius := fun k => if k.val=0 then 2 else 1
  window := fun _ => (1,2)
  park := fun _ => Set.Icc 1 2
  service := fun _ => 1
  split := divide
  quantity := fun _ => 1
  fleet := 1
  capacity := 1
  speed := 1
  fixedCost := fun _ => 1
  distance := fun u v => if u.isSome = v.isSome then 0 else 1
  rate := fun _ _ => 1
  weights := fun _ => 1
def r : Route p := ⟨[(some task,1)],3⟩
def x : Plan p := ⟨a, fun k => if k.val=0 then some r else none⟩
theorem dom : domain d := by
  refine ⟨by norm_num [d],by norm_num [d],by norm_num [d],?_,by norm_num [d],?_,by norm_num [d],?_,?_⟩
  · intro u v; dsimp [d]; split <;> norm_num
  · intro k; dsimp [d]; split <;> norm_num
  · intro s; simp [d,divide]
  · intro b _
    refine ⟨fun u _ => by norm_num [d], ?_⟩
    intro c _; refine ⟨by norm_num [d],?_⟩
    intro w hw
    unfold windows at hw
    generalize (fun j => if b j = c then Set.Icc (d.window j).1 (d.window j).2 ∩ d.park c else ∅) = arg at hw
    change w ∈ divide arg (d.service c) at hw
    unfold divide at hw
    split at hw
    · simp only [List.mem_singleton] at hw; subst w; norm_num
    · simp at hw
theorem siteSet : sites a = {depotCustomer} := by
  ext c
  simp [sites,a,Record,p]
theorem taskSet : tasks d a = {task} := by
  unfold tasks
  rw [siteSet]
  have wnd : windows d a depotCustomer = [(1,2)] := by
    norm_num [windows,d,divide,a,Set.mem_Icc]
  simp [wnd,task]
theorem optimal : selected d a := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j
    rw [siteSet]
    constructor
    · norm_num [WholeReference.sq,d,a,depotCustomer]
    · intro c hc; simp only [Finset.mem_singleton] at hc; subst c; exact le_rfl
  · rw [siteSet]
    intro c hc
    simp only [Finset.mem_singleton] at hc
    subst c
    intro i
    simp [d,a,depotCustomer]
  · intro b _
    constructor
    · rw [siteSet, Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨b 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
    · intro _
      have ha : scatter d a = 0 := by simp [scatter,d,a,WholeReference.sq]
      rw [ha]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _
theorem sched : runs d x := by
  refine ⟨?_,?_,?_⟩
  · change (∑ k : Fin 2, if (x.routes k).isSome then 1 else 0) ≤ d.fleet
    rw [Fin.sum_univ_two]
    norm_num [x,d]
  · intro k q h
    change (if k.val=0 then some r else none) = some q at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      change walk d a k 3 none 0 0 [(some task,1)]
      rw [walk]
      refine ⟨by norm_num [d,task], ?_⟩
      refine ⟨by simp [taskSet],?_,by norm_num [d],?_⟩
      · intro j _; simp [d,hk]
      · norm_num [walk,d,task]
    · contradiction
  · intro u hu
    change u ∈ tasks d a at hu
    rw [taskSet,Finset.mem_singleton] at hu
    subst u
    change (∑ k : Fin 2, visitCount task (x.routes k)) = 1
    simp [Fin.sum_univ_two,x,visitCount,r]
theorem referenceServes : (model p).feasible d x := ⟨optimal,sched⟩
theorem price : (model p).value d x = 3 := by
  change (∑ k : Fin 2, match x.routes k with
    | none => (0:ℝ)
    | some rr => d.weights 0 * d.fixedCost k + d.weights 1 * travel d none rr.visits +
              d.weights 2 * deviation d x.locations rr.visits) = (3:ℝ)
  rw [Fin.sum_univ_two]
  norm_num [x,r,travel,deviation,d,task,windows,divide,a,Set.mem_Icc]
theorem impossible : ¬∃ z, (submitted p).feasible d z := by
  rintro ⟨z,hz⟩
  have h := hz.1 0 1
  norm_num [d] at h
theorem businessFailure :
    (model p).accepts d ∧ (submitted p).accepts d ∧
    (∃ y, (model p).feasible d y ∧ (model p).value d y = 3) ∧
    ¬∃ z, (submitted p).feasible d z :=
  ⟨dom,dom,⟨x,referenceServes,price⟩,impossible⟩
theorem failure : ¬PlanGraph.Equivalent (model p) (submitted p) :=
  PlanGraph.refOnly d x dom referenceServes (by rintro ⟨z,hz,_⟩; exact impossible ⟨z,hz⟩)
#print axioms businessFailure
#print axioms failure
end Search494
end

noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Search494.Coverage
variable {q : Parameter}

-- If any actual visit occurs, the radius of its own locker was checked.
theorem checked (d : Input q) (a : Allocation q) (k : Locker q) (f : ℝ)
    (u : WholeReference.Task q) (vs : List (Option (WholeReference.Task q) × ℝ))
    (loc : Place q) (t l : ℝ) (h : walk d a k f loc t l vs)
    (hv : (vs.filter (fun v => decide (v.1 = some u))).length ≠ 0) :
    withinRadius d a u.1 k := by
  induction vs generalizing loc t l with
  | nil => simp at hv
  | cons v vs ih =>
    rcases v with ⟨opt,z⟩
    cases opt with
    | none =>
      rw [walk] at h
      exact ih _ _ _ h.2.2 (by simpa using hv)
    | some b =>
      rw [walk] at h
      by_cases hb : b = u
      · subst b
        exact h.2.2.1
      · exact ih _ _ _ h.2.2.2.2 (by simpa [hb] using hv)

theorem fromTask (d : Input q) (x : Plan q) (h : runs d x) (j : Record q)
    (hit : ∃ n, (x.locations j,n) ∈ tasks d x.locations) :
    ∃ k, d.radius (d.owner j) ≤ d.serviceRadius k := by
  obtain ⟨n,hn⟩ := hit
  let u : WholeReference.Task q := (x.locations j,n)
  have hs : (∑ k, visitCount u (x.routes k)) = 1 := h.2.2 u hn
  have ex : ∃ k, visitCount u (x.routes k) ≠ 0 := by
    by_contra he
    push_neg at he
    simp [he] at hs
  obtain ⟨k,hk⟩ := ex
  cases hr : x.routes k with
  | none => simp [hr,visitCount] at hk
  | some r =>
    rw [hr,visitCount] at hk
    have ht := checked d x.locations k r.finish u r.visits none 0 0 (h.2.1 k r hr) hk
    exact ⟨k,ht j rfl⟩

-- Outside heterogeneous radii and sites with no task, every successful
-- reference route forces the all-locker condition without assuming it.
theorem homogeneous (d : Input q) (x : Plan q)
    (uniform : ∀ k l, d.serviceRadius k = d.serviceRadius l)
    (covered : ∀ j, ∃ n, (x.locations j,n) ∈ tasks d x.locations) :
    ((model q).feasible d x ↔ (submitted q).feasible d x) ∧
    (model q).value d x = (submitted q).value d x := by
  refine ⟨⟨?_,fun h => h.2⟩,rfl⟩
  intro hx
  refine ⟨?_,hx⟩
  intro j l
  obtain ⟨k,hk⟩ := fromTask d x hx.2 j (covered j)
  rw [← uniform k l]
  exact hk

theorem onlyDifference (d : Input q) (x : Plan q) :
    ((submitted q).feasible d x ↔ allRadii d ∧ (model q).feasible d x) ∧
    (model q).value d x = (submitted q).value d x := ⟨Iff.rfl,rfl⟩
#print axioms fromTask
#print axioms homogeneous
#print axioms onlyDifference
end Search494.Coverage
end

-- Start of r23 mathematical audit
noncomputable section
namespace R23Locker
open WholeReference Search494
open scoped BigOperators
open Classical

-- The only possible service point is forced by the barycentre condition.
lemma atCustomer (y : Plan p) (h : (model p).feasible d y) : y.locations = a := by
  funext j i
  have mem : y.locations j ∈ sites y.locations :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hc := h.1.1.2 _ mem i
  have he : (Finset.univ.filter (fun l => y.locations l = y.locations j)) = {j} := by
    ext l
    have e : l = j := Subsingleton.elim _ _
    simp only [e,Finset.mem_filter, Finset.mem_univ,Finset.mem_singleton,and_self]
  simpa only [he,Finset.card_singleton,Nat.cast_one,one_mul,Finset.sum_singleton] using hc

lemma required (y : Plan p) (h : (model p).feasible d y) :
    visitCount task (y.routes 0) = 1 ∧ y.routes 1 = none := by
  have ha := atCustomer y h
  have ht : task ∈ tasks d y.locations := by rw [ha,taskSet]; simp
  have hz : visitCount task (y.routes 1) = 0 := by
    by_contra bad
    cases e : y.routes 1 with
    | none => simp [e,visitCount] at bad
    | some z =>
      rw [e,visitCount] at bad
      have checked := Search494.Coverage.checked d y.locations 1 z.finish task z.visits
        none 0 0 (h.2.2.1 1 z e) bad
      have witness := checked 0 (by rw [ha]; rfl)
      norm_num [d] at witness
  have visits : (∑ i : Fin 2, visitCount task (y.routes i)) = 1 := h.2.2.2 task ht
  rw [Fin.sum_univ_two, hz, add_zero] at visits
  have active : (y.routes 0).isSome = true := by
    cases e : y.routes 0 with
    | none => simp [e,visitCount] at visits
    | some _ => rfl
  have bound : (∑ i : Fin 2, if (y.routes i).isSome then 1 else 0) ≤ 1 := h.2.1
  rw [Fin.sum_univ_two,active] at bound
  refine ⟨visits,?_⟩
  cases e : y.routes 1 with
  | none => rfl
  | some _ => simp [e] at bound

lemma returnTrip (r : List (Option (WholeReference.Task p) × ℝ)) (loc : Place p) :
    (if loc.isSome then (1:ℝ) else 0) ≤ travel d loc r := by
  induction r generalizing loc with
  | nil => cases loc <;> norm_num [travel,d]
  | cons v rest ih =>
    have h := ih (v.1.map Prod.fst)
    rw [travel]
    generalize v.1.map Prod.fst = k at *
    cases loc <;> cases k <;> norm_num [d] at * <;> linarith

lemma penalty (r : List (Option (WholeReference.Task p) × ℝ)) :
    0 ≤ deviation d a r := by
  induction r with
  | nil => exact le_rfl
  | cons t r ih =>
    obtain ⟨dest,s⟩ := t
    cases dest with
    | none => exact ih
    | some u =>
      rw [deviation]
      exact add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) ih

theorem attained (y : Plan p) (h : (model p).feasible d y) :
    (model p).value d x ≤ (model p).value d y ∧ y.routes 1 = none ∧
      ¬ (submitted p).feasible d y := by
  obtain ⟨visits,idle⟩ := required y h
  refine ⟨?_,idle,fun bad => impossible ⟨y,bad⟩⟩
  rw [price]
  cases e : y.routes 0 with
  | none => simp [e,visitCount] at visits
  | some z =>
    have hw := h.2.2.1 0 z e
    have ht : 2 ≤ travel d none z.visits := by
      cases ez : z.visits with
      | nil => simp [ez,walk] at hw
      | cons v r =>
        obtain ⟨dest,s⟩ := v
        cases dest with
        | none => simp [ez,walk] at hw
        | some u =>
          have hret := returnTrip r (some u.1)
          rw [travel]
          norm_num [d] at *
          linarith
    have hp := penalty z.visits
    rw [← atCustomer y h] at hp
    have he : (model p).value d y = 1 + travel d none z.visits + deviation d y.locations z.visits := by
      simp only [model,expense]
      rw [Fin.sum_univ_two,e,idle]
      simp [d]
    rw [he]
    linarith
#print axioms atCustomer
#print axioms required
#print axioms attained
end R23Locker
end
namespace R23Numbered
noncomputable section
open WholeReference Search494
open scoped BigOperators
open Classical

-- Keep the manuscript's integer labels. Different labels are allowed at coincident
-- coordinates. In particular, impossibility will not use compression of labels.
variable {q : Parameter}
structure Centres (q : Parameter) where
  n : ℕ
  y : Fin n → Point q
  f : Record q → Fin n

def locations (D : Input q) (z : Centres q) : Prop :=
  z.n ≤ q.records ∧ Function.Surjective z.f ∧
  (∀ j, let C := Finset.univ.filter fun a => z.f a = j
        ∀ i, z.y j i = (∑ a ∈ C, D.home a i) / C.card) ∧
  (∀ a j, Real.sqrt (WholeReference.sq (D.home a) (z.y (z.f a))) ≤
            Real.sqrt (WholeReference.sq (D.home a) (z.y j))) ∧
  (∀ a, Real.sqrt (WholeReference.sq (D.home a) (z.y (z.f a))) ≤ D.radius (D.owner a)) ∧
  allRadii D

def distortion (D : Input q) (z : Centres q) :=
  ∑ a, WholeReference.sq (D.home a) (z.y (z.f a))
def priority (D : Input q) (z : Centres q) :=
  locations D z ∧ ∀ other, locations D other →
    z.n ≤ other.n ∧ (z.n = other.n → distortion D z ≤ distortion D other)

-- Even the first tier of the optimisation has no solution, regardless of
-- the number of proposed sites, the partition or the later route decisions.
theorem cannotSite :
    (¬ ∃ z, locations d z) ∧ (¬ ∃ z, priority d z) := by
  have none : ¬ ∃ z, locations d z := by
    rintro ⟨z,h⟩
    have bad := h.2.2.2.2.2 0 1
    norm_num [d] at bad
  exact ⟨none,fun ⟨z,h⟩ => none ⟨z,h.1⟩⟩

-- An explicit row array with both depot visits; the inactive locker has no rows.
abbrev Row := Option (WholeReference.Task p) × ℝ
def rows (o : Option (Route p)) : List Row :=
  match o with
  | none => []
  | some z => (none,0) :: (z.visits ++ [(none,z.finish)])
def windowAt (u : WholeReference.Task p) :=
  ((windows d a u.1).get? u.2).getD (0,0)

-- Every consecutive pair of depot rows is a trip, even for repeated returns.
def trip (s : List Row) (i j : ℕ) :=
  i < j ∧ j < s.length ∧ (s.get? i).bind Prod.fst = none ∧
    (s.get? j).bind Prod.fst = none ∧
    ∀ k, i < k → k < j → ((s.get? k).bind Prod.fst).isSome = true
theorem routeDetails :
    rows (x.routes 0) = [(none,0),(some task,1),(none,3)] ∧
    rows (x.routes 1) = [] ∧
    2 ≤ (rows (x.routes 0)).length - 1 ∧
    (rows (x.routes 0)).length - 1 ≤ 2*(tasks d a).card ∧
    (∀ i j, trip (rows (x.routes 0)) i j ↔ i=0 ∧ j=2) ∧
    windowAt task = (1,2) ∧ d.service task.1 = 1 ∧
    d.quantity task ≤ d.capacity ∧
    0 + d.distance none (some task.1) / d.speed ≤ 1 ∧
    1 + d.service task.1 + d.distance (some task.1) none / d.speed ≤ 3 := by
  have lengths : (rows (x.routes 0)).length = 3 := rfl
  refine ⟨rfl,rfl,by decide,by rw [lengths,taskSet]; norm_num,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    constructor
    · rintro ⟨a₁,a₂,a₃,a₄,_⟩
      rw [lengths] at a₂
      have hi : i ≠ 1 := by intro e; subst i; cases a₃
      have hj : j ≠ 1 := by intro e; subst j; cases a₄
      omega
    · rintro ⟨rfl,rfl⟩
      refine ⟨by decide,by decide,rfl,rfl,?_⟩
      intro k h h'
      rw [show k = 1 by omega]
      rfl
  · norm_num [windowAt,task,windows,d,divide,a,Set.mem_Icc]
  · rfl
  · exact le_rfl
  · norm_num [d]
  · norm_num [d]

theorem exactSeparation :
    domain d ∧ (model p).feasible d x ∧ (model p).value d x = 3 ∧
    (∀ y, (model p).feasible d y →
      3 ≤ (model p).value d y ∧ rows (y.routes 1) = []) ∧
    (¬ ∃ z, locations d z) ∧ (¬ ∃ z, priority d z) := by
  refine ⟨dom,referenceServes,price,?_,cannotSite⟩
  intro y h
  obtain ⟨e,unused,_⟩ := R23Locker.attained y h
  rw [price] at e
  exact ⟨e,by rw [unused]; rfl⟩
#print axioms cannotSite
#print axioms routeDetails
#print axioms exactSeparation
end
end R23Numbered
