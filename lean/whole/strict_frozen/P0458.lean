import Submission
import PlanGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- P0458. The public tie breaker may use remaining resources. The
   manuscript's δ₁(i,X) can see only the type and the *entire* optimal
   allocation. Different LP optima cannot encode the budget in this
   example, since at both relevant histories the optimum is unique. -/
namespace ProbeTie
open WholeReference ModelJudge
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
abbrev p : Parameter := ⟨1,1⟩

def d : Input p where
  typeProb := fun _ => 1
  outcomeProb := fun _ _ => 1/2
  reward := fun _ k => if k=0 then -2 else 1
  resource := 2
  probes := 2
  arrivals := fun _ => 3
  realized := [(0,1),(0,1),(0,0)]

theorem accepts : (model p).accepts d := by
  refine ⟨by decide,by simp [d,p],?_⟩
  intro j
  refine ⟨by norm_num [d],by norm_num [d],fun _ => by norm_num [d],
      by norm_num [d,p,Fin.sum_univ_two],?_,?_⟩
  · intro i k h
    fin_cases i <;> fin_cases k <;> norm_num [d] at h ⊢
  · norm_num [d,p,Fin.last]

def schedule (t y : ℝ) : Volumes p where
  direct := fun _ => 0
  probe := fun _ => y
  reject := fun _ => t-y
  hire := fun _ k => if k=0 then 0 else y/2
  decline := fun _ k => if k=0 then y/2 else 0

def quantity (t h b : Nat) : ℝ := if h=0 then 0 else min (t:ℝ) b
def sol (t h b : Nat) := schedule t (quantity t h b)
def choices (t h b : Nat) : Choices p where
  first := fun _ =>
    let y := quantity t h b
    if (t:ℝ)-y < y ∨ (t:ℝ)-y = y ∧ h=1 then .probe else .reject
  second := fun _ k => decide (k ≠ 0)

def x : Decision p where
  volume := sol 3 2 2
  policy := choices
  solution := sol

theorem two (f : Outcome p → ℝ) : (∑ k, f k) = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem score (a : Volumes p) :
    obj d a = - (a.direct 0)/2 - 2*a.hire 0 0 + a.hire 0 1 := by
  norm_num [obj,d,two]
  ring

theorem scoreSol (t h b : Nat) : obj d (sol t h b) = quantity t h b / 2 := by
  rw [score]
  simp [sol,schedule]

theorem bounds (t h b : Nat) (hb : b ≤ 2) :
    0 ≤ quantity t h b ∧ quantity t h b ≤ b ∧ quantity t h b ≤ t ∧
    quantity t h b / 2 ≤ h := by
  unfold quantity
  split_ifs with hz
  · simp
  refine ⟨le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _),min_le_right _ _,min_le_left _ _,?_⟩
  have h2 : (b:ℝ) ≤ 2 := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  linarith [min_le_right (t:ℝ) (b:ℝ)]

theorem feasibleSol (t h b : Nat) (hb : b ≤ 2) :
    feasibleLP d h b (fun _ => t) (sol t h b) := by
  obtain ⟨a,c,s,v⟩ := bounds t h b hb
  refine ⟨?_,?_,?_⟩
  · simpa [sol,schedule,two] using v
  · simpa [p,sol,schedule] using c
  · intro j
    refine ⟨le_rfl,a,sub_nonneg.mpr s,by simp [sol,schedule],?_⟩
    intro k
    fin_cases k <;> norm_num [sol,schedule,d] <;> constructor <;> linarith

/-- Every feasible allocation obeys these scalar inequalities. -/
theorem constraints {t h b : Nat} {a : Volumes p}
    (ha : feasibleLP d h b (fun _ => t) a) :
    a.direct 0 + (a.hire 0 0 + a.hire 0 1) ≤ h ∧ a.probe 0 ≤ b ∧
    0 ≤ a.direct 0 ∧ 0 ≤ a.probe 0 ∧ 0 ≤ a.reject 0 ∧
    a.direct 0+a.probe 0+a.reject 0=t ∧
    0 ≤ a.hire 0 0 ∧ 0 ≤ a.decline 0 0 ∧ a.hire 0 0+a.decline 0 0=1/2*a.probe 0 ∧
    0 ≤ a.hire 0 1 ∧ 0 ≤ a.decline 0 1 ∧ a.hire 0 1+a.decline 0 1=1/2*a.probe 0 := by
  obtain ⟨g,l,e,k,f⟩ := ha.2.2 0
  obtain ⟨r,s,t'⟩ := f 0
  exact ⟨by simpa [two] using ha.1,by simpa [p] using ha.2.1,
    g,l,e,k,r,s,t',f 1⟩

theorem optimal (t h b : Nat) (hb : b ≤ 2) :
    best d h b (fun _ => t) (sol t h b) := by
  refine ⟨feasibleSol t h b hb,?_⟩
  intro a ha
  obtain ⟨c1,c2,c3,_c4,c5,c6,c7,_c8,_c9,_c10,c11,c12⟩ := constraints (t:=t) ha
  rw [scoreSol,score]
  unfold quantity
  split_ifs with hh
  · subst h
    norm_num at c1
    linarith
  · rw [le_div_iff (by norm_num : (0:ℝ)<2)]
    exact le_min (by linarith) (by linarith)

theorem unique {h : Nat} (hh : h ≠ 0) (a : Volumes p)
    (ha : best d h 1 (fun _ => (2:ℝ)) a) : a = schedule 2 1 := by
  have hf : feasibleLP d h 1 (fun _ => ((2:Nat):ℝ)) a := by simpa using ha.1
  have v := ha.2 (sol 2 h 1) (by simpa using feasibleSol 2 h 1 (by decide))
  rw [scoreSol,score] at v
  norm_num [quantity,hh] at v
  obtain ⟨_c1,c2,c3,_c4,_c5,c6,c7,_c8,c9,_c10,c11,c12⟩ := constraints (t:=2) hf
  norm_num at c2 c6
  have a1 : a.direct = (schedule 2 1).direct := by
    funext j
    have he : j=0 := Subsingleton.elim .. 
    rw [he]
    change a.direct 0 = 0
    linarith
  have a2 : a.probe = (schedule 2 1).probe := by
    funext j
    rw [show j=0 from Subsingleton.elim ..]
    change a.probe 0 = 1
    linarith
  have a3 : a.reject = (schedule 2 1).reject := by
    funext j
    rw [show j=0 from Subsingleton.elim ..]
    change a.reject 0 = 2-1
    linarith
  have a4 : a.hire = (schedule 2 1).hire := by
    funext j k
    rw [show j=0 from Subsingleton.elim ..]
    fin_cases k <;> norm_num [schedule] <;> linarith
  have a5 : a.decline = (schedule 2 1).decline := by
    funext j k
    rw [show j=0 from Subsingleton.elim ..]
    fin_cases k <;> norm_num [schedule] <;> linarith
  calc
    a = Volumes.mk a.direct a.probe a.reject a.hire a.decline := rfl
    _ = _ := by rw [a1,a2,a3,a4,a5]

theorem validRule (t h b : Nat) (hb : b ≤ 2) : policyRule d x t h b := by
  refine ⟨by simpa [d,x] using optimal t h b hb,?_⟩
  intro j
  obtain ⟨a,_,s,_⟩ := bounds t h b hb
  constructor
  · intro m
    simp only [x,choices,sol,schedule]
    split_ifs with g
    · cases m <;> simp [firstScore,schedule] <;> rcases g with g|⟨g,_⟩ <;> linarith
    · have k : quantity t h b ≤ (t:ℝ)-quantity t h b := le_of_not_gt (fun v => g (Or.inl v))
      cases m <;> simp [firstScore,schedule] <;> linarith
  · intro _ k
    fin_cases k <;> norm_num [x,choices,sol,schedule] <;> linarith

theorem reference : (model p).feasible d x := by
  refine ⟨by simpa [d,x] using feasibleSol 3 2 2 (by decide),?_⟩
  exact fun t h b _ _ _ hb => validRule t h b hb

theorem histories :
    (x.policy 3 2 2).first 0 = .probe ∧
    (x.policy 3 2 2).second 0 0 = false ∧
    (x.policy 3 2 2).second 0 1 = true ∧
    0 < d.outcomeProb 0 0 ∧ 0 < d.outcomeProb 0 1 ∧
    (x.policy 2 1 1).first 0 = .probe ∧
    (x.policy 2 2 1).first 0 = .reject := by
  norm_num [x,choices,quantity,d]

/-- Necessary consequence of L189-191,202 at the two positive histories. -/
def usesRule (pl : Plan p) :=
  ∃ (δ : Public p → Volumes p → First) (f : Nat → Volumes p),
    ∀ h : Nat, h=1 ∨ h=2 → best d h 1 (fun _ => (2:ℝ)) (f h) ∧
      (pl.policy 2 h 1).first 0 = δ 0 (f h)

theorem cannotLift : ¬ usesRule ((model p).observe d x) := by
  rintro ⟨δ,f,h⟩
  have e := h 1 (.inl rfl)
  have g := h 2 (.inr rfl)
  have a := e.2
  have b := g.2
  rw [unique (by decide) _ e.1] at a
  rw [unique (by decide) _ g.1] at b
  change (x.policy 2 1 1).first 0 = _ at a
  change (x.policy 2 2 1).first 0 = _ at b
  rw [histories.2.2.2.2.2.1] at a
  rw [histories.2.2.2.2.2.2] at b
  exact First.noConfusion (a.trans b.symm)


def price (z : Volumes p) : ℝ :=
  (∑ i, (∑ k, d.outcomeProb i k * d.reward i k) * z.direct i) +
  ∑ i, ∑ k, d.reward i k * z.hire i k

theorem priceEquals (z : Volumes p) : price z = obj d z := by
  simp only [price,obj,mul_comm,add_comm]

/-- Read the quantified maximizers of the frozen model in their actual
    order, resource / probes / time. No optimality axiom is postulated. -/
theorem solves (z : Plan p) (hz : (submitted p).feasible d z) :
    ∃ (f : Nat → Nat → Nat → Volumes p) (δ : Volumes p → Choices p),
      (∀ h b t : Nat, best d h b (fun i => (t:ℝ) * d.typeProb i) (f h b t)) ∧
      (∀ h b t : Nat, 0 < t → z.policy h b t = δ (f h b t)) ∧
      (∀ a, (δ a).first 0 = .reject → a.probe 0 ≤ a.reject 0) := by
  obtain ⟨f,δ,rule,h⟩ := hz.2.2.2.2.2.2.1
  refine ⟨f,δ,?_,fun i j k => (h i j k).2.2,?_⟩
  · intro i j k
    refine ⟨(h i j k).1,?_⟩
    intro y hy
    have opt : price y ≤ price (f i j k) := (h i j k).2.1 y hy
    simpa only [priceEquals] using opt
  · intro a he
    have chosen := (rule a 0).1
    rw [he] at chosen
    exact chosen.2

/-- At (2,2,1) the indexed submission requires an optimizer for one
    period with two units of both budgets. Reject cannot win this LP. -/
theorem mustProbe (a : Volumes p)
    (ha : best d 2 2 (fun i => (1:ℝ)*d.typeProb i) a) :
    a.reject 0 < a.probe 0 := by
  have hf : feasibleLP d 2 2 (fun _ => ((1:Nat):ℝ)) a := by simpa [d] using ha.1
  have v := ha.2 (sol 1 2 2) (by simpa [d] using feasibleSol 1 2 2 (by decide))
  rw [scoreSol,score] at v
  norm_num [quantity] at v
  obtain ⟨_,_,c3,_,_,c6,c7,_,_,_,c11,c12⟩ := constraints (t:=1) hf
  norm_num at c6
  linarith

theorem blocked (z : Plan p) (hz : (submitted p).feasible d z) :
    z.policy ≠ x.policy := by
  intro he
  obtain ⟨f,δ,hb,hc,hr⟩ := solves z hz
  have eq := hc 2 2 1 (by decide)
  rw [he] at eq
  have reject : (δ (f 2 2 1)).first 0 = .reject := by
    rw [← eq]
    exact histories.2.2.2.2.2.2
  have opt := hb 2 2 1
  exact (not_le.mpr (mustProbe _ (by simpa using opt))) (hr _ reject)

/-- Correcting just the order of arguments cannot fix this witness.
    The two distinct positive histories have the same unique optimizer. -/
theorem evenPermuted (z : Plan p) (hz : (submitted p).feasible d z) :
    ¬ ∀ t h b, z.policy h b t = x.policy t h b := by
  intro he
  obtain ⟨f,δ,hb,hc,_⟩ := solves z hz
  apply cannotLift
  refine ⟨fun j a => (δ a).first j,fun h => f h 1 2,?_⟩
  intro h _
  refine ⟨by simpa [d] using hb h 1 2,?_⟩
  change (x.policy 2 h 1).first 0 = (δ (f h 1 2)).first 0
  rw [← he,hc h 1 2 (by decide)]

theorem different : ¬ ∀ q, PlanGraph.Equivalent (model q) (submitted q) := by
  intro h
  obtain ⟨z,hz,obs,_⟩ := ((h p).2 d accepts _ _).mp ⟨x,reference,rfl,rfl⟩
  change z = (model p).observe d x at obs
  exact blocked z hz (congrArg (fun y : Plan p => y.policy) obs)
end
end ProbeTie
#print axioms ProbeTie.reference
#print axioms ProbeTie.histories
#print axioms ProbeTie.unique
#print axioms ProbeTie.priceEquals
#print axioms ProbeTie.solves
#print axioms ProbeTie.mustProbe
#print axioms ProbeTie.blocked
#print axioms ProbeTie.evenPermuted
#print axioms ProbeTie.different
