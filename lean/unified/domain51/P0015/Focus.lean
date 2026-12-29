import Bridge

/-!
P0015.  Quantify over the actual fields of a finite itinerary instance.
F02 reads the union of the declared itinerary-scenario rows.  F04 uses
the displayed definitions of B and K.  We also audit the incompatible
parenthetical explanation of K, independently of the F02 convention.
-/

open WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000
noncomputable section
namespace Statement15

variable {p : Parameter}

-- Enumerate Rall as Fin p.routes. No data outside Rall is requested.
-- Entries of numerical tables outside their operative sets are unused.
structure Data (p : Parameter) where
  relevant : S p → I p → Bool
  owns : (s : S p) → {i : I p // relevant s i = true} → R p → Bool
  eligible : (s : S p) → {i : I p // relevant s i = true} → R p → Bool
  nonscheduled : S p → R p → Bool
  arc : S p → R p → R p → Bool
  limit : ℕ
  prob : S p → {a : ℝ // 0 ≤ a ∧ a ≤ 1}
  selection : I p → {a : ℝ // 0 ≤ a}
  base : ℝ
  running : R p → ℝ
  adjustment : S p → I p → R p → ℝ
  insertion : S p → I p → R p → ℝ
  price : P15Price p

def encode (d : Data p) : Input p where
  relevant := d.relevant
  belongs := fun s i r =>
    if h : d.relevant s i = true then d.owns s ⟨i,h⟩ r else false
  insertable := fun s i r =>
    if h : d.relevant s i = true then d.eligible s ⟨i,h⟩ r else false
  nonscheduled := d.nonscheduled
  allRoute := fun _ => true
  arc := d.arc
  routeLimit := d.limit
  probability := fun s => (d.prob s).val
  chooseCost := fun i => (d.selection i).val
  baseCost := d.base
  runCost := d.running
  adjustment := d.adjustment
  insertCost := d.insertion
  linkCost := fun _ => d.price

def zeroTable (p : Parameter) : Input p → P15Table p :=
  fun _ _ _ _ => false

theorem declaredUnion (d : Data p) (i : I p) (r : R p) :
    (∃ s, (encode d).belongs s i r = true) ↔
    (∃ s, ∃ h : d.relevant s i = true, d.owns s ⟨i,h⟩ r = true) := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases h : d.relevant s i = true
    · exact ⟨s, h, by simpa [encode,h] using hs⟩
    · simp [encode,h] at hs
  · rintro ⟨s,h,hs⟩
    exact ⟨s, by simpa [encode,h] using hs⟩

theorem filledTable (d : Data p) :
    p15Fill (encode d) (zeroTable p (encode d)) = (encode d).belongs := by
  funext s i r
  by_cases h : d.relevant s i = true <;> simp [p15Fill,encode,h,zeroTable]

theorem coverage (d : Data p) :
    p15CoverageAgreement (encode d) (zeroTable p (encode d)) := by
  intro i r _
  rw [filledTable]

-- This also characterizes every harmless alternative to extension by zero.
theorem completionCriterion (d : Data p) (a : P15Table p) :
    p15CoverageAgreement (encode d) a ↔
    ∀ s i r, d.relevant s i ≠ true → a s i r = true →
      ∃ t, ∃ h : d.relevant t i = true, d.owns t ⟨i,h⟩ r = true := by
  constructor
  · intro ha s i r hs hr
    apply (declaredUnion d i r).mp
    exact (ha i r rfl).mp ⟨s, by simpa [p15Fill,encode,hs] using hr⟩
  · intro ha i r _
    constructor
    · rintro ⟨s,hs⟩
      by_cases h : d.relevant s i = true
      · exact ⟨s, (p15FillDeclared (encode d) a s i r h).symm.trans hs⟩
      · apply (declaredUnion d i r).mpr
        exact ha s i r h (by simpa [p15Fill,encode,h] using hs)
    · intro hu
      obtain ⟨s,h,hs⟩ := (declaredUnion d i r).mp hu
      exact ⟨s, by simpa [p15Fill,encode,h] using hs⟩

def reference (p : Parameter) : ModelJudge.Model (Data p) (Plan p) (Value p) where
  Raw := fun d => (model p).Raw (encode d)
  accepts := fun d => (model p).accepts (encode d)
  feasible := fun d => (model p).feasible (encode d)
  observe := fun d => (model p).observe (encode d)
  value := fun d => (model p).value (encode d)
  sense := (model p).sense

def formal (p : Parameter) : ModelJudge.Model (Data p) (Plan p) (Value p) where
  Raw := fun _ => Plan p × (S p → ℝ)
  accepts := fun d =>
    (p15Math p (zeroTable p) (fun _ => d.price)).accepts (encode d)
  feasible := fun d w =>
    p15Lift (encode d) (zeroTable p (encode d)) d.price w.1 w.2
  observe := fun _ w => w.1
  value := fun d w => p15Total (encode d) w.1 w.2
  sense := .min

theorem domains (d : Data p) :
    (reference p).accepts d ↔ (formal p).accepts d :=
  ⟨fun h => ⟨fun s => (d.prob s).property, h.2, fun i => (d.selection i).property⟩,
   fun h => ⟨fun s => (h.1 s).1, h.2.1⟩⟩

theorem exactGraph (d : Data p) (q : Plan p) (v : Value p) :
    PlanGraph.Reachable (reference p) d q v ↔
    PlanGraph.Reachable (formal p) d q v :=
  p15Transfer (zeroTable p) (fun _ => d.price) (encode d)
    (coverage d) (fun _ _ _ _ => rfl) q v

theorem allPlans (p : Parameter) :
    PlanGraph.Strict.AllFeasible (reference p) (formal p) :=
  PlanGraph.Strict.allFeasible_iff.mpr ⟨rfl,fun d _ => exactGraph d⟩

theorem includingAcceptance (p : Parameter) :
    ModelJudge.Equivalent (reference p) (formal p) := by
  refine ⟨rfl, domains, ?_⟩
  intro d q v
  exact and_congr (domains d) (exactGraph d q v)

-- Two relevant itineraries. Route 0 belongs to itinerary 0 and can
-- be inserted into itinerary 1. The statement permits this distinction.
abbrev sizeK : Parameter := ⟨2,1,1⟩

def sample : Data sizeK where
  relevant := fun _ _ => true
  owns := fun _ i _ => decide (i.val = 0)
  eligible := fun _ i _ => decide (i.val = 1)
  nonscheduled := fun _ _ => false
  arc := fun _ _ _ => false
  limit := 1
  prob := fun _ => ⟨1,zero_le_one,le_refl _⟩
  selection := fun _ => ⟨0,le_refl _⟩
  base := 0
  running := fun _ => 0
  adjustment := fun _ _ _ => 0
  insertion := fun _ _ _ => 0
  price := fun _ _ => 0

def selectOwner : Plan sizeK where
  chosen := fun i => decide (i = 0)
  direct := fun _ _ _ => false
  inserted := fun _ _ _ => false
  removed := fun _ _ _ => false
  linked := fun _ _ _ => false

theorem sampleAccepted : (reference sizeK).accepts sample := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  change (∑ _ : Fin 1, (1 : ℝ)) = 1
  simp

theorem sampleOK : (reference sizeK).feasible sample selectOwner := by
  apply (p15Split (encode sample) selectOwner).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [p15Legal,selectOwner]
  · change (∑ i : Fin 2, p15Bit (decide (i = 0))) ≤ ((1 : ℕ) : ℝ)
    norm_num [Fin.sum_univ_two,p15Bit]
  · intro r _
    simp [encode,sample,selectOwner,I,S,sizeK,p15Bit,Fin.sum_univ_two]
  · intro s r h
    contradiction
  · intro s r _ _
    simp [selectOwner,p15Bit]
  · intro s r _
    simp [selectOwner,p15Bit]
  · intro s i _
    simp [selectOwner,p15Bit]
    split <;> simp

-- K uses B in the displayed set definition. The text in parentheses
-- instead identifies K with H ∩ E. This equality need not hold.
def bothK (d : Data p) : Prop :=
  ∀ s i r, (p15B (encode d) s i r = true ↔
    p15Y (encode d) s i r = true ∧ p15A (encode d) s i r = true)

theorem incompatibleGloss : ¬ bothK sample := by
  intro h
  have hin : p15InsertUnion (encode sample) 0 0 = true := by
    unfold p15InsertUnion
    exact decide_eq_true ⟨1,rfl⟩
  have hb : p15B (encode sample) 0 0 0 = true := by
    unfold p15B
    rw [hin]
    rfl
  have hbad : false = true := ((h 0 0 0).mp hb).2
  cases hbad

-- Any completion that enforces both readings on each accepted plan
-- is refuted at a legitimate input, with no unused affiliation or
-- scenario-specific charge anywhere in the construction.
theorem enforcingBothFails
    (m : ModelJudge.Model (Data sizeK) (Plan sizeK) (Value sizeK))
    (h : ∀ d w, m.feasible d w → bothK d) :
    ¬ PlanGraph.Strict.AllFeasible (reference sizeK) m := by
  intro eq
  obtain ⟨w,hw,_,_⟩ := eq.2.1 sample sampleAccepted selectOwner sampleOK
  exact incompatibleGloss (h sample w hw)

theorem bothAsDomainFails
    (m : ModelJudge.Model (Data sizeK) (Plan sizeK) (Value sizeK))
    (h : ∀ d, m.accepts d → bothK d) :
    ¬ ModelJudge.Equivalent (reference sizeK) m := by
  intro eq
  exact incompatibleGloss (h sample ((eq.2.1 sample).mp sampleAccepted))

-- The archived generator sets live[0,r] when r vanished in every
-- scenario, and marks an itinerary active if a base route survives.
-- These rules make the union in F02 exactly the day-ahead catalog.
theorem generatorUnion
    (catalog : I p → R p → Bool) (live : S p → R p → Bool)
    (survives : ∀ r, ∃ s, live s r = true) (i : I p) (r : R p) :
    (∃ s, (∃ t, catalog i t = true ∧ live s t = true) ∧
      catalog i r = true ∧ live s r = true) ↔ catalog i r = true := by
  constructor
  · rintro ⟨_,_,hr,_⟩
    exact hr
  · intro hr
    obtain ⟨s,hs⟩ := survives r
    exact ⟨s,⟨r,hr,hs⟩,hr,hs⟩

-- The code's scenario charge is strictly more expressive even when
-- the sole possible arc runs from an earlier to a later route.
-- This is an interface witness, not a claim about a particular seed.
abbrev sizePrices : Parameter := ⟨2,2,2⟩

private theorem sumI (f : I sizePrices → ℝ) :
    (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
private theorem sumR (f : R sizePrices → ℝ) :
    (∑ r, f r) = f 0 + f 1 := Fin.sum_univ_two f
private theorem sumS (f : S sizePrices → ℝ) :
    (∑ s, f s) = f 0 + f 1 := Fin.sum_univ_two f

def timed : Input sizePrices where
  relevant := fun _ _ => true
  belongs := fun _ i r => decide (i.val = r.val)
  insertable := fun _ _ _ => false
  nonscheduled := fun _ _ => false
  allRoute := fun _ => true
  arc := fun _ r t => decide (r.val < t.val)
  routeLimit := 2
  probability := fun _ => 1 / 2
  chooseCost := fun _ => 0
  baseCost := 0
  runCost := fun _ => 0
  adjustment := fun _ _ _ => 0
  insertCost := fun _ _ _ => 0
  linkCost := fun s _ _ => if s.val = 0 then 4 else 6

def useIn (u : S sizePrices) : Plan sizePrices where
  chosen := fun _ => true
  direct := fun _ i r => decide (i.val = r.val)
  inserted := fun _ _ _ => false
  removed := fun _ _ _ => false
  linked := fun s r t => decide (s = u ∧ r.val < t.val)

theorem noLoops : ∀ s r, timed.arc s r r = false := by
  simp [timed]

theorem timedAccepted : (model sizePrices).accepts timed := by
  constructor
  · intro s
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  · change (∑ _ : Fin 2, (1 : ℝ) / 2) = 1
    norm_num [Fin.sum_univ_two]

theorem timedOK (u : S sizePrices) : (model sizePrices).feasible timed (useIn u) := by
  apply (p15Split timed (useIn u)).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro s i r
      simp [useIn,p15Y,timed]
    · intro s r t h
      exact decide_eq_true (of_decide_eq_true h).2
  · change (∑ _ : Fin 2, (1 : ℝ)) ≤ ((2 : ℕ) : ℝ)
    norm_num [Fin.sum_univ_two]
  · intro r _
    change Fin 2 at r
    refine Fin.cases ?_ (fun j => ?_) r
    · simp only [sumI]
      norm_num [timed,useIn,I,S,sizePrices,p15Bit]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [sumI]
      norm_num [timed,useIn,I,S,sizePrices,p15Bit]
  · intro s r h
    contradiction
  · intro s r _ _
    simp [useIn,p15Bit]
  · intro s r _
    have hr : ∀ t, p15Rw timed s t = true := by
      intro t
      unfold p15Rw
      exact decide_eq_true ⟨t,by simp [p15Y,timed]⟩
    simp only [sumI,sumR,hr,if_true]
    change Fin 2 at r
    by_cases h : s = u
    · refine Fin.cases ?_ (fun j => ?_) r
      · norm_num [hr,useIn,h,I,R,sizePrices,p15Bit,Fin.sum_univ_two]
        split <;> norm_num
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        norm_num [hr,useIn,h,I,R,sizePrices,p15Bit,Fin.sum_univ_two]
        split <;> norm_num
    · refine Fin.cases ?_ (fun j => ?_) r
      · norm_num [hr,useIn,h,I,R,sizePrices,p15Bit,Fin.sum_univ_two]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        norm_num [hr,useIn,h,I,R,sizePrices,p15Bit,Fin.sum_univ_two]
  · intro s i _
    simp only [sumR]
    change Fin 2 at i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [timed,useIn,R,sizePrices,p15Bit,Fin.sum_univ_two]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      norm_num [timed,useIn,R,sizePrices,p15Bit,Fin.sum_univ_two]

theorem timedValues :
    (model sizePrices).value timed (useIn 0) = 2 ∧
    (model sizePrices).value timed (useIn 1) = 3 := by
  have e (u : S sizePrices) :
      (model sizePrices).value timed (useIn u) =
      p15Total timed (useIn u)
        (fun s => p15G timed (timed.linkCost s) (useIn u) s) := by
    change (∑ i, timed.chooseCost i * p15Bit ((useIn u).chosen i)) +
      (∑ s, timed.probability s *
        ((∑ i, ∑ r,
          ((timed.baseCost + timed.runCost r) * p15Bit ((useIn u).direct s i r) -
            (if timed.nonscheduled s r then 0
              else timed.adjustment s i r * p15Bit ((useIn u).direct s i r)) +
            timed.insertCost s i r * p15Bit ((useIn u).inserted s i r) -
            timed.adjustment s i r * p15Bit ((useIn u).removed s i r))) +
          ∑ r, ∑ t, (timed.linkCost s r t - timed.baseCost) *
            p15Bit ((useIn u).linked s r t))) = _
    simp [p15Total,p15G,timed]
  rw [e, e]
  simp only [p15Total,p15G,sumS,sumR,sumI]
  norm_num [p15Total,p15G,timed,useIn,p15Bit,S,I,R,sizePrices,Fin.sum_univ_two]

theorem scenarioInterfaceDiffers (a : Input sizePrices → P15Table sizePrices)
    (c : Input sizePrices → P15Price sizePrices) :
    ¬ PlanGraph.Strict.AllFeasible (model sizePrices) (p15Math sizePrices a c) := by
  intro he
  have both := (PlanGraph.Strict.allFeasible_iff.mp he).2 timed timedAccepted
  have h0 := ((p15Project a c timed (useIn 0) 2).mp ((both (useIn 0) 2).mp
    ⟨useIn 0,timedOK 0,rfl,timedValues.1⟩)).2.2
  have h1 := ((p15Project a c timed (useIn 1) 3).mp ((both (useIn 1) 3).mp
    ⟨useIn 1,timedOK 1,rfl,timedValues.2⟩)).2.2
  have eq :
      p15Total timed (useIn 0) (p15G timed (c timed) (useIn 0)) =
      p15Total timed (useIn 1) (p15G timed (c timed) (useIn 1)) := by
    simp only [p15Total,p15G,sumS,sumR,sumI]
    norm_num [p15Total,p15G,timed,useIn,p15Bit,S,I,R,sizePrices,Fin.sum_univ_two]
  have hh : (2 : ℝ) = 3 := h0.symm.trans (eq.trans h1)
  norm_num at hh

end Statement15
end

#print axioms Statement15.declaredUnion
#print axioms Statement15.completionCriterion
#print axioms Statement15.allPlans
#print axioms Statement15.includingAcceptance
#print axioms Statement15.incompatibleGloss
#print axioms Statement15.enforcingBothFails
#print axioms Statement15.bothAsDomainFails
#print axioms Statement15.generatorUnion
#print axioms Statement15.noLoops
#print axioms Statement15.scenarioInterfaceDiffers
