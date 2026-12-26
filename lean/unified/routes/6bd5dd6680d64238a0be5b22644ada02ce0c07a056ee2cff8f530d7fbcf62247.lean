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
set_option maxHeartbeats 8000000
-- The old station has type 0. Its former service has no eligible type-0 bus
-- in the next plan. One new type-1 bus is bought and carries five passengers.
abbrev P : GParam := ⟨1,1,1,2,1,1⟩
def present (c : Charger P) := c = 1
def dat (past : ℝ) : GInput P where
  electric := fun _ => Finset.univ
  conventional := fun _ => ∅
  oldBus := fun _ => false
  oldType := fun _ => 0
  charger := fun _ => {1}
  onRoute := fun _ => Finset.univ
  eligibleRoutes := fun _ _ => Finset.univ
  eligibleBuses := fun _ c => if present c then Finset.univ else ∅
  alternatives := fun _ _ c => if present c then Finset.univ else ∅
  stops := fun _ _ _ _ => Finset.univ
  required := fun _ _ _ _ => 1
  depot := fun _ => false
  existingSite := fun _ => true
  existingPlant := fun _ => true
  powerSites := fun _ => Finset.univ
  oldLinks := fun _ => Finset.univ
  oldPlugs := fun _ c => if present c then 0 else 1
  oldPoints := fun _ c => if present c then 0 else 1
  maxPoints := fun _ => 2
  plugsPerPoint := fun _ => 1
  busLimit := fun _ _ => 1
  oldFleet := fun _ _ => 0
  oldConventional := fun _ _ => 0
  oldUsing := fun _ _ _ => 0
  busCapacity := fun _ => 5
  demand := fun _ => 5
  target := fun _ => 5
  cycle := fun _ => 10
  lowInterval := fun _ => 10
  highInterval := fun _ => 20
  chargeTime := fun _ _ _ => 10
  timeLimit := fun _ _ _ => 2
  existingTime := fun _ _ c => if present c then 0 else past
  plugPower := fun _ => 1
  supply := fun _ => 2
  siteCapital := fun _ => 1
  siteOperating := fun _ => 1
  pointCapital := fun _ => 1
  pointOperating := fun _ => 1
  busCapital := fun _ => 1
  busOperating := fun _ _ => 1
  stationCost := 1
  capitalBudget := 2
  operatingBudget := 2
  linkCost := fun _ _ => 1
def plan : Decision P where
  buses := fun _ _ c => if present c then 1 else 0
  remaining := fun _ _ => 0
  opened := fun _ => false
  plugs := fun _ c => if present c then 1 else 0
  points := fun _ c => if present c then 1 else 0
  station := fun _ => true
  link := fun _ _ => true
  passenger := fun _ => 5
  scenario := fun _ _ c _ => decide (present c)
  callAt := fun _ _ _ c _ => decide (present c)
  siteUse := fun _ _ _ c => decide (present c)
  routePlugs := fun _ _ c => if present c then 1 else 0
  byTime := fun _ _ c => if present c then 1 else 0
  byBus := fun _ _ c => if present c then 1 else 0
  useTime := fun _ _ _ => true
  pickOld := fun _ _ c => !(decide (present c))
  pickBus := fun _ _ _ c => decide (present c)
theorem valid (past : ℝ) : (gold P).accepts (dat past) := by
  norm_num [gold,model,dat,P,present,Fin.forall_fin_two,Fin.forall_fin_succ,Fin.sum_univ_two,Fin.sum_univ_one]
theorem serves (past : ℝ) : (gold P).feasible (dat past) plan := by
  dsimp only [gold,model]
  norm_num [dat,plan,P,present,routeData,schemes,counts,infrastructure,budgets,enabled,bit,
    conventionalSeats,sumNewStations,Fin.forall_fin_two,Fin.forall_fin_succ,Fin.sum_univ_two,Fin.sum_univ_one]
  constructor <;> rw [Fin.sum_univ_two] <;> norm_num
theorem score (past : ℝ) : (gold P).value (dat past) plan = 4 := by
  dsimp only [gold,model]
  norm_num [dat,plan,P,present,conventionalSeats,sumNewStations,bit,Fin.sum_univ_two,Fin.sum_univ_one]
theorem needsInteger (past : ℝ) (x : (submitted P).Raw (dat past))
    (h : (submitted P).feasible (dat past) x) : ∃ n : ℕ, past = (n:ℝ) := by
  dsimp only [submitted] at h
  have a := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0
  have b := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 0
  clear h
  norm_num [dat,present,P] at a b
  rw [a] at b
  norm_num at b
  exact ⟨_,le_antisymm b.1 b.2⟩
theorem noSubmission (x : (submitted P).Raw (dat (1/2))) :
    ¬ (submitted P).feasible (dat (1/2)) x := by
  intro h
  obtain ⟨n,e⟩ := needsInteger _ _ h
  cases n with
  | zero => norm_num at e
  | succ k =>
    rw [Nat.cast_succ] at e
    linarith only [e,Nat.cast_nonneg (α:=ℝ) k]
theorem fullClaim : ¬ PlanGraph.Equivalent (gold P) (submitted P) := by
  apply PlanGraph.refOnly (a := gold P) (b := submitted P) (dat (1/2)) plan (valid _) (serves _)
  rintro ⟨x,h,_⟩
  exact noSubmission x h

namespace Historical
variable {p : GParam}
def selected (d : GInput p) (j : Site p) (r : Route p) (c : Charger p) :=
  d.depot j = false ∧ r ∈ d.eligibleRoutes j c
def noVehicle (d : GInput p) (j : Site p) (r : Route p) (c : Charger p) :=
  selected d j r c ∧ d.eligibleBuses r c = ∅
def capacity (d : GInput p) (j : Site p) (c : Charger p) :=
  (d.maxPoints j:ℝ)*d.plugsPerPoint c
def oldBound (d : GInput p) (x : Decision p) (j : Site p) (r : Route p) (c : Charger p) :=
  d.existingTime j r c ≤ (x.byTime j r c:ℝ) ∧
    (x.byTime j r c:ℝ) ≤ d.existingTime j r c + d.timeLimit j r c*(1-bit (x.pickOld j r c))
def carry (d : GInput p) (old : Site p → Route p → Charger p → ℕ) :=
  ∀ j r c, noVehicle d j r c → d.existingTime j r c = (old j r c:ℝ) ∧
    d.existingTime j r c ≤ d.timeLimit j r c ∧ d.existingTime j r c ≤ capacity d j c
def repair (d : GInput p) (old : Site p → Route p → Charger p → ℕ) (x : Decision p) : Decision p :=
  {x with
    byTime := fun j r c => if noVehicle d j r c then old j r c else x.byTime j r c
    useTime := fun j r c => if noVehicle d j r c then false else x.useTime j r c}

theorem keepCounts (d : GInput p) (old : Site p → Route p → Charger p → ℕ) (x : Decision p)
    (hc : carry d old) (j : Site p) (r : Route p) (c : Charger p) (h : counts d x j r c) :
    counts d (repair d old x) j r c ∧ (selected d j r c → oldBound d (repair d old x) j r c) := by
  by_cases none : noVehicle d j r c
  · obtain ⟨eq,tt,lim⟩ := hc j r c none
    have empty := none.2
    have a := h.2.2 none.1.1 none.1.2
    have bus : x.byBus j r c = 0 := by simpa only [empty,Finset.sum_empty] using a.1
    have plug : x.routePlugs j r c = 0 := by
      have e := a.2.2.1
      rw [bus] at e
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast e)
    have choose : x.pickOld j r c = true := by
      have e := a.2.2.2.2.2.1
      cases z : x.pickOld j r c <;> simp [empty,bit,z] at e ⊢
    rw [eq] at tt lim
    unfold capacity at lim
    constructor
    · refine ⟨fun e => ⟨?_,(h.1 e).2⟩,h.2.1,?_⟩
      · simpa only [repair,none,if_true] using tt
      · intro _ _
        simp only [repair,none,if_true]
        refine ⟨a.1,?_,a.2.2.1,?_,?_,a.2.2.2.2.2.1,?_⟩
        · simp [plug]
        · simpa [bit,plug] using (sub_nonpos.mpr lim)
        · simp [bit,bus,plug]
        · simp [empty]
    · intro _
      simp [oldBound,repair,none,choose,bit,eq]
  · constructor
    · simpa only [repair,counts,none,if_false] using h
    · intro use
      have hn : (d.eligibleBuses r c).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun z => none ⟨use,z⟩)
      obtain ⟨b,hb⟩ := hn
      have t := ((h.2.2 use.1 use.2).2.2.2.2.2.2 b hb).2.2
      simpa only [oldBound,repair,none,if_false] using t

def archive (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ ∃ old, carry d old}
def exactTime (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ ∀ j r c, selected d j r c → oldBound d x j r c}
theorem stable (p : GParam) : PlanGraph.Equivalent (archive p) (exactTime p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d ⟨_,old,hc⟩ x ⟨fleet,scheme,infr,ct,bu⟩
    have eq := fun j r c => keepCounts d old x hc j r c (ct j r c)
    exact ⟨repair d old x,⟨⟨fleet,scheme,infr,fun j r c => (eq j r c).1,bu⟩,fun j r c => (eq j r c).2⟩,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,h.1,rfl,rfl⟩

-- Exact separating condition for any empty-compatible set.
theorem forcedTime (d : GInput p) (x : Decision p) (j : Site p) (r : Route p) (c : Charger p)
    (h : (exactTime p).feasible d x) (u : noVehicle d j r c) :
    d.existingTime j r c = (x.byTime j r c:ℝ) := by
  have a := ((h.1.2.2.2.1 j r c).2.2 u.1.1 u.1.2).2.2.2.2.2.1
  have b := h.2 j r c u.1
  have choose : x.pickOld j r c = true := by
    cases z : x.pickOld j r c <;> simp [u.2,bit,z] at a ⊢
  simpa [oldBound,choose,bit,le_antisymm_iff] using b
end Historical

/- The statement lists 15 auxiliary records explicitly.  Represent those records on
   their actual support, extending by zero outside it.  This version applies the
   activation rules only on *new* depots, uses new-site costs and requires an
   attained maximum even when no compatible model is available. -/
namespace Statement
variable {p : GParam}
abbrev Vars (p : GParam) := GPlan p ×
  (Route p → Bus p → Charger p → Bool) × (Route p → Bus p → Bool) ×
  (Bus p → Charger p → Bool) × (Route p → Bool) ×
  (Route p → Bus p → Charger p → Scen p → Bool) ×
  (Site p → Route p → Bus p → Charger p → Scen p → Bool) ×
  (Site p → Route p → Bus p → Charger p → Bool) ×
  (Site p → Route p → Charger p → Nat) × (Site p → Route p → Charger p → Nat) ×
  (Site p → Route p → Charger p → Nat) × (Site p → Route p → Charger p → Bool) ×
  (Site p → Route p → Bus p → Charger p → Bool) ×
  (Site p → Route p → Charger p → Bool) × (Site p → Route p → Charger p → Bool) ×
  (Site p → Charger p → Bool)
abbrev use (z : Vars p) := z.2.1
abbrev modelChoice (z : Vars p) := z.2.2.1
abbrev fleet (z : Vars p) := z.2.2.2.1
abbrev line (z : Vars p) := z.2.2.2.2.1
abbrev scen (z : Vars p) := z.2.2.2.2.2.1
abbrev call (z : Vars p) := z.2.2.2.2.2.2.1
abbrev site (z : Vars p) := z.2.2.2.2.2.2.2.1
abbrev count (z : Vars p) := z.2.2.2.2.2.2.2.2.1
abbrev clock (z : Vars p) := z.2.2.2.2.2.2.2.2.2.1
abbrev plugs (z : Vars p) := z.2.2.2.2.2.2.2.2.2.2.1
abbrev old (z : Vars p) := z.2.2.2.2.2.2.2.2.2.2.2.1
abbrev pick (z : Vars p) := z.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev etaT (z : Vars p) := z.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev etaB (z : Vars p) := z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev active (z : Vars p) := z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
def keep (d : GInput p) (r : Route p) (b : Bus p) (c : Charger p) :=
  b ∈ d.electric r ∧ c ∈ d.charger b
def loc (d : GInput p) (j : Site p) (r : Route p) (c : Charger p) :=
  d.depot j ≠ true ∧ r ∈ d.eligibleRoutes j c
def fresh (d : GInput p) (j : Site p) :=
  d.depot j = true ∧ d.existingSite j ≠ true

def support (d : GInput p) (z : Vars p) : Prop :=
  (∀ r b c, ¬ keep d r b c → (z.1.buses r b c : ℝ) = 0 ∧ bit (use z r b c) = 0) ∧
  (∀ r b, b ∉ d.conventional r → (z.1.remaining r b : ℝ) = 0) ∧
  (∀ r b, b ∉ d.electric r → bit (modelChoice z r b) = 0) ∧
  (∀ b c, ¬ (d.oldBus b ≠ true ∧ c ∈ d.charger b) → bit (fleet z b c) = 0) ∧
  (∀ r b c s, ¬ (keep d r b c ∧ s ∈ d.alternatives r b c) → bit (scen z r b c s) = 0) ∧
  (∀ j r b c s, ¬ (((keep d r b c ∧ s ∈ d.alternatives r b c) ∧ j ∈ d.stops r b c s) ∧ j ∈ d.onRoute r) → bit (call z j r b c s) = 0) ∧
  (∀ j r b c, ¬ (keep d r b c ∧ j ∈ d.onRoute r) → bit (site z j r b c) = 0) ∧
  (∀ j r c, ¬ loc d j r c → (count z j r c : ℝ) + clock z j r c + plugs z j r c +
    bit (old z j r c) + bit (etaT z j r c) + bit (etaB z j r c) = 0) ∧
  (∀ j r b c, ¬ (loc d j r c ∧ b ∈ d.eligibleBuses r c) → bit (pick z j r b c) = 0) ∧
  (∀ j c, ¬ fresh d j → bit (active z j c) = 0) ∧
  (∀ j, d.existingSite j = true → bit (z.1.opened j) = 0)

def seat (d : GInput p) (z : Vars p) (r : Route p) :=
  ∑ b ∈ d.electric r, ∑ c ∈ d.charger b, d.busCapacity b * z.1.buses r b c
def total (d : GInput p) (z : Vars p) (r : Route p) :=
  (∑ b ∈ d.electric r, ∑ c ∈ d.charger b, (z.1.buses r b c : ℝ)) +
  ((∑ b ∈ d.electric r, (d.oldFleet r b : ℝ)) + (∑ b ∈ d.conventional r, (z.1.remaining r b : ℝ)))
def records (d : GInput p) (z : Vars p) : Prop :=
  (∀ r b c, keep d r b c → bit (use z r b c) ≤ (z.1.buses r b c : ℝ) ∧
    (z.1.buses r b c : ℝ) ≤ d.busLimit r b * bit (use z r b c)) ∧
  (∀ r b, b ∈ d.electric r → bit (modelChoice z r b) = ∑ c ∈ d.charger b, bit (use z r b c)) ∧
  (∀ r b, b ∈ d.electric r ∧ d.oldBus b = true →
    (∑ c ∈ d.charger b, bit (use z r b c)) ≤ bit (use z r b (d.oldType b))) ∧
  (∀ b c, d.oldBus b ≠ true ∧ c ∈ d.charger b →
    let n := ∑ r, if b ∈ d.electric r then bit (use z r b c) else 0
    bit (fleet z b c) ≤ n ∧ n ≤ p.routes * bit (fleet z b c)) ∧
  (∀ b, d.oldBus b ≠ true → (∑ c ∈ d.charger b, bit (fleet z b c)) ≤ 1) ∧
  (∀ r, let n := ∑ b ∈ d.electric r, bit (modelChoice z r b)
        bit (line z r) ≤ n ∧ n ≤ (∑ _ ∈ d.electric r,(1:ℝ)) * bit (line z r)) ∧
  (∀ r b, b ∈ d.conventional r → (z.1.remaining r b : ℝ) ≤ (d.oldConventional r b : ℝ)) ∧
  (∀ r, d.target r * bit (line z r) ≤ seat d z r + conventionalSeats d z.1 r) ∧
  (∀ r, 0 ≤ z.1.passenger r ∧ z.1.passenger r ≤ d.demand r ∧
    z.1.passenger r ≤ seat d z r ∧ z.1.passenger r ≤ d.target r * bit (line z r)) ∧
  (∀ r, d.lowInterval r * total d z r ≤ d.cycle r * bit (line z r) ∧
    d.cycle r * bit (line z r) ≤ d.highInterval r * total d z r)

def options (d : GInput p) (z : Vars p) : Prop :=
  (∀ r b c, keep d r b c →
    bit (use z r b c) ≤ ∑ s ∈ d.alternatives r b c, bit (scen z r b c s)) ∧
  (∀ r b c s, keep d r b c ∧ s ∈ d.alternatives r b c →
    (∑ j ∈ d.stops r b c s, bit (call z j r b c s)) = d.required r b c s * bit (scen z r b c s)) ∧
  (∀ j r b c, keep d r b c → bit (site z j r b c) =
    ∑ s ∈ d.alternatives r b c, bit (call z j r b c s))

def need (d : GInput p) (z : Vars p) (j : Site p) (r : Route p) (b : Bus p) (c : Charger p) :=
  d.chargeTime j b c * bit (site z j r b c) / d.lowInterval r
def timeRows (d : GInput p) (z : Vars p) : Prop :=
  (∀ j r c, loc d j r c → (count z j r c : ℝ) =
    ∑ b ∈ d.eligibleBuses r c, ((z.1.buses r b c : ℝ) + d.oldUsing r b c)) ∧
  (∀ j r c, loc d j r c → (count z j r c : ℝ) ≤
    ∑ b ∈ d.electric r, ((d.busLimit r b : ℝ) + d.oldFleet r b)) ∧
  (∀ j r c, loc d j r c → (clock z j r c : ℝ) ≤ d.timeLimit j r c) ∧
  (∀ j r c, loc d j r c →
    bit (old z j r c) + (∑ b ∈ d.eligibleBuses r c, bit (pick z j r b c)) = 1) ∧
  (∀ j r c, loc d j r c → d.existingTime j r c ≤ (clock z j r c : ℝ) ∧
    (clock z j r c : ℝ) ≤ d.existingTime j r c + d.timeLimit j r c * (1 - bit (old z j r c))) ∧
  (∀ j r b c, loc d j r c ∧ b ∈ d.eligibleBuses r c → need d z j r b c ≤ (clock z j r c : ℝ) ∧
    (clock z j r c : ℝ) ≤ need d z j r b c + d.timeLimit j r c * (1 - bit (pick z j r b c))) ∧
  (∀ j r c, loc d j r c → bit (etaT z j r c) + bit (etaB z j r c) = 1) ∧
  (∀ j r c, loc d j r c →
    (clock z j r c : ℝ) - Historical.capacity d j c * (1 - bit (etaT z j r c)) ≤ plugs z j r c ∧
    (plugs z j r c : ℝ) ≤ clock z j r c) ∧
  (∀ j r c, loc d j r c →
    (count z j r c : ℝ) - Historical.capacity d j c * (1 - bit (etaB z j r c)) ≤ plugs z j r c ∧
    (plugs z j r c : ℝ) ≤ count z j r c) ∧
  (∀ j r c, loc d j r c → (plugs z j r c : ℝ) ≤ min (Historical.capacity d j c) (d.timeLimit j r c))

def Extremes (d : GInput p) (z : Vars p) : Prop :=
  ∀ j r c, loc d j r c →
    IsGreatest (insert (d.existingTime j r c)
      {t | ∃ b ∈ d.eligibleBuses r c, t = need d z j r b c}) (clock z j r c : ℝ) ∧
    (plugs z j r c : ℝ) = min (clock z j r c : ℝ) (count z j r c : ℝ)
theorem extrema (d : GInput p) (z : Vars p) (h : timeRows d z) : Extremes d z := by
  intro j r c a
  obtain ⟨_,_,_,unique,history,vehicles,flip,fromT,fromB,_⟩ := h
  have u := unique j r c a
  have t := history j r c a
  have v := fun b hb => vehicles j r b c ⟨a,hb⟩
  have split := flip j r c a
  have tt := fromT j r c a
  have bb := fromB j r c a
  refine ⟨⟨?_,?_⟩, le_antisymm (le_min tt.2 bb.2) ?_⟩
  · by_cases e : old z j r c = true
    · exact Or.inl (le_antisymm (by simpa [bit,e] using t.2) t.1)
    · have ex : ∃ b ∈ d.eligibleBuses r c, pick z j r b c = true := by
        by_contra q
        push_neg at q
        have zero : (∑ b ∈ d.eligibleBuses r c, bit (pick z j r b c)) = 0 :=
          Finset.sum_eq_zero (fun b hb => by simp [bit,q b hb])
        rw [zero] at u
        simp [bit,e] at u
      obtain ⟨b,hb,hp⟩ := ex
      exact Or.inr ⟨b,hb,le_antisymm (by simpa [bit,hp] using (v b hb).2) (v b hb).1⟩
  · rintro _ (rfl | ⟨b,hb,rfl⟩)
    · exact t.1
    · exact (v b hb).1
  · by_cases e : etaT z j r c = true
    · exact le_trans (min_le_left _ _) (by simpa [bit,e] using tt.1)
    · have f : etaB z j r c = true := by
        cases k : etaB z j r c <;> simp [bit,e,k] at split ⊢
      exact le_trans (min_le_right _ _) (by simpa [bit,f] using bb.1)

def equipment (d : GInput p) (z : Vars p) : Prop :=
  (∀ j c, d.depot j ≠ true → (z.1.plugs j c : ℝ) =
    max 0 ((∑ r ∈ d.eligibleRoutes j c, (plugs z j r c : ℝ)) - d.oldPlugs j c)) ∧
  (∀ j c, d.depot j ≠ true → (z.1.plugs j c : ℝ) ≤ Historical.capacity d j c - d.oldPlugs j c) ∧
  (∀ j c, d.depot j ≠ true →
    ((z.1.plugs j c : ℝ) + d.oldPlugs j c) / d.plugsPerPoint c - d.oldPoints j c ≤ z.1.points j c ∧
    (z.1.points j c : ℝ) ≤ (d.maxPoints j : ℝ) - d.oldPoints j c) ∧
  (∀ j, (∑ c, ((z.1.points j c : ℝ) + d.oldPoints j c)) ≤ d.maxPoints j) ∧
  (∀ j c, fresh d j →
    let n := ∑ r ∈ d.eligibleRoutes j c, bit (line z r)
    bit (active z j c) ≤ n ∧ n ≤ (∑ _ ∈ d.eligibleRoutes j c, (1:ℝ)) * bit (active z j c)) ∧
  (∀ j c, fresh d j →
    (bit (active z j c) ≤ (z.1.points j c : ℝ) ∧ (z.1.points j c : ℝ) ≤ 1) ∧
    d.plugsPerPoint c * bit (active z j c) ≤ z.1.plugs j c ∧
    (z.1.plugs j c : ℝ) ≤ (d.plugsPerPoint c : ℝ) - d.oldPlugs j c) ∧
  (∀ j, d.existingSite j ≠ true →
    let n := ∑ c, ((z.1.points j c : ℝ) + d.oldPoints j c)
    bit (z.1.opened j) ≤ n ∧ n ≤ d.maxPoints j * bit (z.1.opened j)) ∧
  (∀ t, bit (z.1.station t) = ∑ j, bit (z.1.link t j)) ∧
  (∀ t, d.existingPlant t = true → bit (z.1.station t) = 1) ∧
  (∀ t j, d.existingSite j = true ∧ t ∈ d.oldLinks j → bit (z.1.link t j) = 1) ∧
  (∀ j, (∑ c, ((z.1.plugs j c : ℝ) + d.oldPlugs j c)*d.plugPower c) ≤
    ∑ t ∈ d.powerSites j, d.supply t * bit (z.1.station t))

def finance (d : GInput p) (z : Vars p) : Prop :=
  (∑ j, if d.existingSite j ≠ true then d.siteCapital j * bit (z.1.opened j) else 0) +
    (∑ j, ∑ c, d.pointCapital c * z.1.points j c) +
    (∑ r, ∑ b ∈ d.electric r, ∑ c ∈ d.charger b, d.busCapital b * z.1.buses r b c) +
    d.stationCost * (∑ t, if d.existingPlant t ≠ true then bit (z.1.station t) else 0) +
    (∑ t, ∑ j, if d.existingPlant t ≠ true ∧ d.existingSite j ≠ true then d.linkCost t j * bit (z.1.link t j) else 0) ≤ d.capitalBudget ∧
  (∑ j, if d.existingSite j ≠ true then d.siteOperating j * bit (z.1.opened j) else 0) +
    (∑ j, ∑ c, d.pointOperating c * z.1.points j c) +
    (∑ r, ∑ b ∈ d.electric r, d.busOperating r b) ≤ d.operatingBudget

def exactTime (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Vars p
  accepts := (gold p).accepts
  feasible := fun d z => support d z ∧ records d z ∧ options d z ∧
    timeRows d z ∧ equipment d z ∧ finance d z ∧ Extremes d z
  observe := fun _ z => z.1
  value := fun d z => (gold p).value d (Decision.mk z.1 (scen z) (call z) (site z)
    (plugs z) (clock z) (count z) (etaT z) (old z) (pick z))
  sense := (gold p).sense

theorem sumMembers {I : Type} [Fintype I] (s : Finset I) [DecidablePred (· ∈ s)]
    (f : I → ℝ) : (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp
theorem sumBoth {I J : Type} [Fintype I] [Fintype J] (s : Finset I)
    (t : I → Finset J) [DecidablePred (· ∈ s)] [∀ i, DecidablePred (· ∈ t i)]
    (f : I → J → ℝ) : (∑ i, ∑ j, if i ∈ s ∧ j ∈ t i then f i j else 0) =
    ∑ i ∈ s, ∑ j ∈ t i, f i j := by
  rw [← sumMembers s]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [h,sumMembers]
theorem single {I : Type} [Fintype I] [DecidableEq I] (e : I) (f : I → ℝ) :
    (∑ i, if i = e then f i else 0) = f e := by simp
theorem idle (x y : ℝ) : x - min x y = max 0 (x-y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, sub_self,max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

theorem sameValue (d : GInput p) (z : Vars p) :
    (exactTime p).value d z = (submitted p).value d z := by
  have stations : sumNewStations d z.1 =
      ∑ t, if d.existingPlant t ≠ true then bit (z.1.station t) else 0 := by
    unfold sumNewStations
    apply Finset.sum_congr rfl
    intro t _
    cases e : d.existingPlant t <;> simp [e]
  have links : (∑ j, if d.existingSite j then 0 else ∑ t ∈ d.powerSites j, bit (z.1.link t j)) =
      ∑ j, ∑ t, if d.existingSite j ≠ true ∧ t ∈ d.powerSites j then bit (z.1.link t j) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    cases e : d.existingSite j <;> simp [e,sumMembers]
  dsimp only [exactTime,gold,model,submitted,conventionalSeats]
  rw [stations,links]
  simp only [sumMembers,bit,Ne]
  ring

set_option maxHeartbeats 16000000 in
theorem sameRules (d : GInput p) (z : Vars p) :
    (submitted p).feasible d z ↔ support d z ∧ records d z ∧ options d z ∧
    timeRows d z ∧ equipment d z ∧ finance d z := by
  dsimp only [submitted,support,records,options,timeRows,equipment,finance,keep,loc,fresh,
    seat,total,conventionalSeats,need,Historical.capacity,bit,Ne,use,modelChoice,fleet,line,scen,call,site,count,clock,plugs,old,pick,etaT,etaB,active]
  simp only [and_assoc, le_min_iff, sumBoth, sumMembers, single, idle, Finset.sum_add_distrib]
  repeat' first | exact Iff.rfl | refine and_congr ?_ ?_
  all_goals try simp (config := { contextual := true }) only [true_and, sumMembers]
  all_goals try rfl

theorem fullStatement (p : GParam) : PlanGraph.Equivalent (exactTime p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ z h
    obtain ⟨a,b,c,t,e,f,_⟩ := h
    exact ⟨z,(sameRules d z).mpr ⟨a,b,c,t,e,f⟩,rfl,(sameValue d z).symm⟩
  · intro d _ z h
    obtain ⟨a,b,c,t,e,f⟩ := (sameRules d z).mp h
    exact ⟨z,⟨a,b,c,t,e,f,extrema d z t⟩,rfl,sameValue d z⟩

end Statement

end
#print axioms Statement.extrema
#print axioms Statement.fullStatement
#print axioms Historical.keepCounts
#print axioms Historical.stable
#print axioms Historical.forcedTime
#print axioms valid
#print axioms serves
#print axioms score
#print axioms needsInteger
#print axioms noSubmission
#print axioms fullClaim







#check fullClaim

#check Statement.extrema
#check Statement.fullStatement
#check Historical.keepCounts
#check Historical.stable
#check Historical.forcedTime
#check valid
#check serves
#check score
#check needsInteger
#check noSubmission
#check fullClaim
