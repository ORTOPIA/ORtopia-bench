
import Submission
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AllocationWitness
open AllocationVariants
open scoped BigOperators
open Classical
noncomputable section
def d : Input 2 where
  cost := fun prev _ => if prev = none then 1 else 0
  capacity := 1
  target := 1/2
  mass := fun k => if k = 0 then 1 else 0
  mean := 1
  states := fun _ _ => {0,1}
  offers := fun _ _ q _ => if q = 1 then {0,1} else {0}
theorem singleSum (f : Nat → ℝ) (n : Nat) :
    (∑ k : Fin (n+1), d.mass k.val * f k.val) = f 0 := by
  simp [Fin.sum_univ_succ,d]
theorem sumAtZero (f : Nat → ℝ) :
    (∑' k : Nat, d.mass k * f k) = f 0 := by
  rw [tsum_eq_single 0 (by intro k hk; simp [d,hk])]
  simp [d]
theorem seriesAtZero (f : Nat → ℝ) (h : 0 ≤ f 0) :
    series (fun k => d.mass k * f k) = f 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨1, singleSum f 0⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero => simpa using h
  | succ n => exact (singleSum f n).le
theorem accepted : accepts d := by
  have H : series d.mass = 1 := by simpa using seriesAtZero (fun _ => 1) (by norm_num)
  refine ⟨by decide,by norm_num [d],by norm_num [d],by norm_num [d],?_,?_,H,?_,?_⟩
  · intro k; simp [d]; split <;> norm_num
  · intro n; cases n with
    | zero => simp
    | succ n => simpa using (singleSum (fun _ => 1) n).le
  · intro n; cases n with
    | zero => simp [d]
    | succ n => simpa [show d.mean = 1 from rfl] using (singleSum (fun i => ((i+1:Nat):ℝ)) n).le
  · simpa [show d.mean = 1 from rfl] using seriesAtZero (fun i => ((i+1:Nat):ℝ)) (by norm_num)
theorem allowedData : (submitted 2).accepts d := by
  refine ⟨accepted,⟨{0},fun _ => 1,by simp,by simp,by intro i; simp [d]⟩,?_⟩
  intro r hr hn
  refine ⟨by simp [d],?_⟩
  intro i hi he q hq k hk
  have ek : k = 0 := by by_contra a; simp [d,a] at hk
  subst k
  simp only [d,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl|rfl <;> norm_num [boundsOK,d,Set.Nonempty]
theorem lastHalf : continuation .divisible d 1 (1/2) = 1/2 := by
  rw [continuation,seriesAtZero] <;> norm_num
theorem both : 1/2 ≤ continuation .divisible d 2 1 := by
  let rewards := fun k : Nat => {v : ℝ | ∃ x : ℝ, allowed .divisible 1 (k+1:Nat) x ∧
    v = min (x / (k+1:Nat)) (continuation .divisible d 1 (1-x))}
  have member : (1/2:ℝ) ∈ rewards 0 := by
    refine ⟨1/2,by norm_num [allowed],?_⟩
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,lastHalf]
    norm_num
  have bd : BddAbove (rewards 0) := by
    refine ⟨1,?_⟩
    rintro v ⟨x,hx,rfl⟩
    exact (min_le_left _ _).trans (by simpa using (hx.2.1.trans (min_le_left _ _)))
  have w := le_csSup bd member
  change 1/2 ≤ series (fun k => d.mass k * sSup (rewards k))
  rw [seriesAtZero (fun k => sSup (rewards k)) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) w)]
  exact w
def together : Plan 2 := {[0,1]}
def apart : Plan 2 := {[0],[1]}
theorem oneVehicle : (WholeReference.model 2).feasible d together := by
  constructor
  · intro r hr
    have hr' : r = [0,1] := Finset.mem_singleton.mp hr
    subst r
    exact ⟨by decide, by decide, both⟩
  · intro j
    fin_cases j <;> decide
def witness : Evaluation 2 where
  selected := apart
  v := fun r i q => if i=r.length then q else 0
  H := fun _ _ _ _ => 0
theorem twoVehicles : (submitted 2).feasible d witness := by
  refine ⟨?_,?_,?_⟩
  · intro r hr hn
    constructor
    · intro q hq
      rw [sumAtZero]
      simp [d] at hq
      rcases hq with rfl|rfl <;> norm_num [witness]
    intro i hi he q hq
    refine ⟨?_,by simpa [witness] using (summable_zero : Summable (fun _ : Nat => (0:ℝ))),?_⟩
    · intro k hk
      have e : k = 0 := by by_contra a; simp [d,a] at hk
      subst k
      simp [d] at hq
      rcases hq with rfl|rfl <;> by_cases e : i+1 = r.length <;>
        norm_num [witness,d,e,IsGreatest,upperBounds]
    · simp [witness,ne_of_lt he]
  · intro r hr
    simp [witness,apart] at hr
    rcases hr with rfl|rfl <;> norm_num [d,witness]
  · intro j
    change (apart.filter (fun r => j ∈ r)).card = 1
    fin_cases j <;> decide
theorem needTwo (x : Evaluation 2) (h : (submitted 2).feasible d x) :
    2 ≤ x.selected.card := by
  have short (r : Route 2) (hr : r ∈ x.selected) : r.length = 1 := by
    obtain ⟨ne,nd,qual⟩ := h.2.1 r hr
    have pos : 0 < r.length := List.length_pos.mpr ne
    by_contra bad
    have long : 1 < r.length := by omega
    obtain ⟨last,recurs⟩ := h.1 r ne nd
    have capZero : x.v r 2 0 ≤ 0 := by
      by_cases e : 2 = r.length
      · have idx : x.v r 2 0 = x.v r r.length 0 := congrArg (fun n : Nat => x.v r n 0) e
        rw [idx,last 0 (by simp [d]),sumAtZero]
        norm_num
      · obtain ⟨hmax,_,v⟩ := recurs 2 (by decide) (by omega) 0 (by simp [d])
        rw [v,sumAtZero]
        obtain ⟨a,ha,eq⟩ := (hmax 0 (by norm_num [d])).1
        simp [d] at ha
        subst a
        rw [←eq]
        exact (min_le_left _ _).trans (by norm_num)
    obtain ⟨hmax,_,v⟩ := recurs 1 (by decide) long 1 (by simp [d])
    change (1/2:ℝ) ≤ x.v r 1 1 at qual
    rw [v,sumAtZero] at qual
    obtain ⟨a,ha,eq⟩ := (hmax 0 (by norm_num [d])).1
    rw [←eq] at qual
    simp [d] at ha
    rcases ha with rfl|rfl
    · have h := qual.trans (min_le_left _ _)
      norm_num at h
    · have h := qual.trans (min_le_right _ _)
      norm_num at h
      linarith
  have cover (j : Customer 2) : [j] ∈ x.selected := by
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (h.2.2 j)
    have mem := Finset.mem_filter.mp (show r ∈ x.selected.filter (fun r => j ∈ r) by rw [hr];simp)
    obtain ⟨i,ei⟩ := List.length_eq_one.mp (short r mem.1)
    rw [ei] at mem
    simp at mem
    exact mem.2.symm ▸ mem.1
  have sub : apart ⊆ x.selected := by
    intro r hmem
    simp [apart] at hmem
    rcases hmem with rfl|rfl <;> apply cover
  exact le_trans (by decide : 2 ≤ apart.card) (Finset.card_le_card sub)
theorem cost (x : Plan 2) : (∑ r in x, travel d none r) = (x.card:ℝ) := by
  have noCost (j : Customer 2) (r : Route 2) : travel d (some j) r = 0 := by
    induction r generalizing j with
    | nil => simp [travel,d]
    | cons i r ih => rw [travel, ih]; simp [d]
  have unit (r : Route 2) : travel d none r = 1 := by
    cases r with
    | nil => simp [travel,d]
    | cons i r => rw [travel,noCost];simp [d]
  simp [unit]
theorem optimalGap :
    (WholeReference.model 2).accepts d ∧ (submitted 2).accepts d ∧
    IsLeast {v | ∃ x, (WholeReference.model 2).feasible d x ∧ (WholeReference.model 2).value d x = v} 1 ∧
    IsLeast {v | ∃ x, (submitted 2).feasible d x ∧ (submitted 2).value d x = v} 2 := by
  refine ⟨accepted,allowedData,⟨⟨together,oneVehicle,?_⟩,?_⟩,⟨⟨witness,twoVehicles,?_⟩,?_⟩⟩
  · exact (cost together).trans (by simp [together])
  · rintro v ⟨x,hx,rfl⟩
    have hc : 0 < x.card := by
      have hh := hx.2 0
      exact lt_of_lt_of_le (by rw [hh];decide) (Finset.card_filter_le x (fun r => (0 : Customer 2) ∈ r))
    change (1:ℝ) ≤ ∑ r in x, travel d none r
    rw [cost]; exact_mod_cast hc
  · exact (cost apart).trans (by norm_num [apart])
  · rintro v ⟨x,hx,rfl⟩
    change (2:ℝ) ≤ ∑ r in x.selected, travel d none r
    rw [cost]; exact_mod_cast needTwo x hx
#print axioms optimalGap
end
end AllocationWitness

namespace RecursiveDelivery
open AllocationVariants
open scoped BigOperators
open Classical
noncomputable section
variable {n : ℕ}
def visible (d : Input n) (r : Route n) :=
  d.capacity ∈ d.states r 1 ∧
  ∀ i, 0 < i → i < r.length → ∀ q ∈ d.states r i, ∀ k, 0 < d.mass k → boundsOK d r i q (k+1)
def finalFill (d : Input n) (q : ℝ) :=
  ∑' k : ℕ, d.mass k * (min q (k+1:ℕ)/(k+1:ℕ))
def backward (d : Input n) (r : Route n) : ℕ → ℕ → ℝ → ℝ
  | 0, _, q => finalFill d q
  | m+1, i, q => ∑' k : ℕ, d.mass k * sSup ((fun a : ℝ =>
      min (a/(k+1:ℕ)) (backward d r m (i+1) (q-a))) '' d.offers r i q (k+1))
theorem agreed (d : Input n) (x : Evaluation n) (hx : (submitted n).feasible d x)
    (hm : ∀ k, 0≤d.mass k) (r : Route n) (ne : r≠[]) (nd : r.Nodup) (ok : visible d r)
    (m i : ℕ) (hi : 0<i) (h : i+m=r.length) (q : ℝ) (hq : q ∈ d.states r i) :
    x.v r i q = backward d r m i q := by
  induction m generalizing i q with
  | zero =>
    have he : i=r.length := by omega
    subst i
    exact (hx.1 r ne nd).1 q hq
  | succ m ih =>
    have lt : i < r.length := by omega
    obtain ⟨best,_,avg⟩ := (hx.1 r ne nd).2 i hi lt q hq
    rw [avg,backward]
    apply tsum_congr
    intro k
    rcases (hm k).eq_or_lt with z|p
    · rw [←z,zero_mul,zero_mul]
    have ee : ((fun a : ℝ => min (a/(k+1:ℕ)) (backward d r m (i+1) (q-a))) ''
        d.offers r i q (k+1)) =
        ((fun a : ℝ => min (a/(k+1:ℕ)) (x.v r (i+1) (q-a))) '' d.offers r i q (k+1)) := by
      apply Set.image_congr
      intro a ha
      have hq' := ((ok.2 i hi lt q hq k p).2 a ha).2
      rw [ih (i+1) (by omega) (by omega) (q-a) hq']
    rw [ee,(best k p).csSup_eq]
def qualification (d : Input n) (r : Route n) :=
  r≠[] ∧ r.Nodup ∧ d.target ≤ backward d r (r.length-1) 1 d.capacity
theorem planCertificate (d : Input n) (x : Evaluation n)
    (hm : ∀ k, 0≤d.mass k) (hv : ∀ r : Route n, r≠[] → r.Nodup → visible d r)
    (hx : (submitted n).feasible d x) :
    (∀ r ∈ x.selected, qualification d r) ∧
    (∀ j : Customer n, (x.selected.filter fun r => j ∈ r).card = 1) ∧
    (submitted n).value d x = ∑ r ∈ x.selected, travel d none r := by
  refine ⟨?_,hx.2.2,rfl⟩
  intro r hr
  obtain ⟨ne,nd,ge⟩ := hx.2.1 r hr
  have pos : 0 < r.length := List.length_pos.mpr ne
  have eq := agreed d x hx hm r ne nd (hv r ne nd) (r.length-1) 1 (by decide) (by omega)
    d.capacity (hv r ne nd).1
  exact ⟨ne,nd,ge.trans_eq eq⟩
#print axioms agreed
#print axioms planCertificate
end
end RecursiveDelivery
namespace DemandLaw
open AllocationVariants
open scoped BigOperators
noncomputable section
variable {n : ℕ}
def primitive (d : Input n) (x : ℕ) := if x=0 then 0 else d.mass (x-1)
def support (d : Input n) := {x : ℕ | 0<x ∧ 0<primitive d x}
def joint (d : Input n) (v : Customer n → ℕ) := ∏ i, primitive d (v i)
def weighted (D : Finset ℕ) (w : ℕ → ℕ) (x : ℕ) :=
  if x ∈ D then (w x:ℝ)/(∑ i ∈ D,(w i:ℝ)) else 0
theorem normalize (D : Finset ℕ) (w : ℕ → ℕ)
    (nonempty : D.Nonempty) (pw : ∀ i ∈ D, 0<w i) :
    (∑ i ∈ D, weighted D w i)=1 ∧ (∀ i, 0<weighted D w i ↔ i ∈ D) := by
  have pos : 0 < ∑ i ∈ D,(w i:ℝ) :=
    Finset.sum_pos (fun i hi => Nat.cast_pos.mpr (pw i hi)) nonempty
  constructor
  · rw [Finset.sum_congr rfl (show ∀ i ∈ D, weighted D w i = (w i:ℝ)/(∑ j ∈ D,(w j:ℝ)) from
       fun i hi => if_pos hi),←Finset.sum_div, div_self (ne_of_gt pos)]
  · intro i
    by_cases hi : i ∈ D
    · exact ⟨fun _ => hi,fun _ => by rw [weighted,if_pos hi];exact div_pos (Nat.cast_pos.mpr (pw i hi)) pos⟩
    · simp [weighted,hi]
theorem singletonDemand (d : Input n) (v : Customer n → ℕ) (i : Customer n)
    (hz : v i=0) : joint d v=0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [primitive,hz])
#print axioms normalize
#print axioms singletonDemand
end
end DemandLaw

namespace RecursiveDelivery
noncomputable section
open AllocationVariants Classical
variable {n : ℕ}
-- The operational rules are exogenous. This value uses only the current demand.
def alternatives (d : Input n) (r : Route n) (i : ℕ) (q : ℝ) (a : ℕ) :=
  (fun x : ℝ => min (x/(a:ℝ)) (backward d r (r.length-(i+1)) (i+1) (q-x))) ''
    d.offers r i q a
def calculate (d : Input n) (s : Plan n) : Evaluation n where
  selected := s
  v := fun r i => backward d r (r.length-i) i
  H := fun r i q a => sSup (alternatives d r i q a)
-- Direct translation of the manuscript's input clause wellDefined.
def operational (d : Input n) : Prop :=
  ∀ r : Route n, r≠[] → r.Nodup → ∀ i, 0<i → i<r.length → ∀ q ∈ d.states r i,
    (∀ k, 0<d.mass k → ∃ z, IsGreatest (alternatives d r i q (k+1)) z) ∧
    Summable (fun k => |d.mass k * sSup (alternatives d r i q (k+1))|)
theorem reconstruct (d : Input n) (s : Plan n) (hd : operational d)
    (routes : ∀ r ∈ s, qualification d r)
    (clients : ∀ j : Customer n, (s.filter fun r => j ∈ r).card=1) :
    (submitted n).feasible d (calculate d s) := by
  refine ⟨?_,routes,clients⟩
  intro r ne nd
  constructor
  · intro q hq
    change backward d r (r.length-r.length) r.length q = _
    rw [Nat.sub_self,backward]
    rfl
  intro i hi lt q hq
  obtain ⟨existsMax,summ⟩ := hd r ne nd i hi lt q hq
  refine ⟨?_,summ,?_⟩
  · intro k hk
    obtain ⟨v,hv⟩ := existsMax k hk
    change IsGreatest (alternatives d r i q (k+1)) (sSup (alternatives d r i q (k+1)))
    rw [hv.csSup_eq]
    exact hv
  change backward d r (r.length-i) i q = _
  rw [show r.length-i=r.length-(i+1)+1 by omega,backward]
  rfl
theorem exactRoutePlans (d : Input n)
    (hm : ∀ k, 0≤d.mass k) (hv : ∀ r : Route n, r≠[] → r.Nodup → visible d r)
    (hd : operational d) (s : Plan n) (c : ℝ) :
    (∃ x : Evaluation n, (submitted n).feasible d x ∧ x.selected=s ∧ (submitted n).value d x=c) ↔
    (∀ r ∈ s, qualification d r) ∧
    (∀ j : Customer n, (s.filter fun r => j ∈ r).card=1) ∧
    ∑ r ∈ s, travel d none r=c := by
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    obtain ⟨q,cover,val⟩ := planCertificate d x hm hv hx
    exact ⟨q,cover,val.symm⟩
  · rintro ⟨q,h,cost⟩
    exact ⟨calculate d s,reconstruct d s hd q h,rfl,cost⟩
#print axioms reconstruct
#print axioms exactRoutePlans
end
end RecursiveDelivery


namespace RecursiveDelivery
noncomputable section
open AllocationVariants DemandLaw Classical
variable {n : ℕ}
-- Dropping zero-mass demands is valid for every payoff, including the
-- Bellman maximum and terminal fill. Positive mass is forced by normalisation.
theorem supports (d : Input n) (hm : ∀ k, 0 ≤ d.mass k) (hn : HasSum d.mass 1) :
    (support d).Nonempty ∧ ∀ f : ℕ → ℝ,
    (∑' k, d.mass k * f (k+1)) =
    ∑' k, if k+1 ∈ support d then primitive d (k+1) * f (k+1) else 0 := by
  have positive (k : ℕ) : k+1 ∈ support d ↔ 0 < d.mass k := by
    simp [support,primitive]
  constructor
  · by_contra no
    have allzero : d.mass = fun _ => 0 := by
      funext k
      exact le_antisymm (le_of_not_gt (fun h => no ⟨_,(positive k).mpr h⟩)) (hm k)
    have bad := hn.tsum_eq
    simp [allzero] at bad
  intro f
  apply tsum_congr
  intro k
  rw [positive]
  rcases (hm k).eq_or_lt with z|h
  · simp [←z]
  · simp [h,primitive]
-- In the reverse direction infer well-definedness of all auxiliary maxima
-- and costs from the certificate. No compactness of an unknown action domain.
theorem inferOperations (d : Input n) (hm : ∀ k, 0≤d.mass k)
    (hv : ∀ r : Route n, r≠[] → r.Nodup → visible d r)
    (x : Evaluation n) (hx : (submitted n).feasible d x) : operational d := by
  intro r ne nd i hi lt q hq
  obtain ⟨best,absSum,_⟩ := (hx.1 r ne nd).2 i hi lt q hq
  have vis := hv r ne nd
  have he (k : ℕ) (hp : 0 < d.mass k) :
      IsGreatest (alternatives d r i q (k+1)) (x.H r i q (k+1)) := by
    have same : alternatives d r i q (k+1) =
        ((fun a : ℝ => min (a/(k+1:ℕ)) (x.v r (i+1) (q-a))) '' d.offers r i q (k+1)) := by
      apply Set.image_congr
      intro a ha
      have hq' := ((vis.2 i hi lt q hq k hp).2 a ha).2
      rw [agreed d x hx hm r ne nd vis (r.length-(i+1)) (i+1) (by omega) (by omega) (q-a) hq']
    rw [same]
    exact best k hp
  refine ⟨fun k hp => ⟨_,he k hp⟩,?_⟩
  have eq : (fun k => |d.mass k * sSup (alternatives d r i q (k+1))|) =
      fun k => |d.mass k * x.H r i q (k+1)| := by
    funext k
    rcases (hm k).eq_or_lt with z|p
    · simp [←z]
    · rw [(he k p).csSup_eq]
  rw [eq]
  exact absSum

theorem allRoutes (d : Input n) (hm : ∀ k, 0 ≤ d.mass k) (hn : HasSum d.mass 1)
    (hv : ∀ r : Route n, r≠[] → r.Nodup → visible d r)
    (s : Plan n) (c : ℝ) :
    (∃ x : Evaluation n, (submitted n).feasible d x ∧ x.selected=s ∧ (submitted n).value d x=c) ↔
    (support d).Nonempty ∧ operational d ∧
    (∀ r ∈ s, qualification d r) ∧
    (∀ j : Customer n, (s.filter fun r => j ∈ r).card=1) ∧
    ∑ r ∈ s, travel d none r=c := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := h
    have ho := inferOperations d hm hv x hx
    exact ⟨(supports d hm hn).1,ho,(exactRoutePlans d hm hv ho s c).mp ⟨x,hx,e⟩⟩
  · exact fun h => (exactRoutePlans d hm hv h.2.1 s c).mpr h.2.2
#print axioms supports
#print axioms inferOperations
#print axioms allRoutes
end
end RecursiveDelivery
