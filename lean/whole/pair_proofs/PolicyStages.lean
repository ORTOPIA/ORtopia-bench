import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open MeasureTheory
open private past policy feasiblePolicy stage localSet total measurableData from WholeReference
open scoped BigOperators
namespace PolicyStages
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- This is an independent transcription of draft sections 1-4.
-- A real stage has number 1..T; the fixed x₀ is not an element of T p.
def number (t : T p) : ℕ := t.val + 1
def history (t : T p) (ω : Path p) : Path p :=
  fun s i => if number s ≤ number t then ω s i else 0
def adapted (x : Plan p) : Prop :=
  ∀ t, (∀ ω η : Path p, (∀ s, number s ≤ number t → ω s = η s) → x.action t ω = x.action t η) ∧
    ∀ i, Measurable (fun ω => x.action t ω i)
def link (d : Input p) (x : Plan p) (ω : Path p) (t : T p) (r : Fin (p.states t)) : ℝ :=
  if h : number t = 1 then 0 else
    let s : T p := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    ∑ i, d.previousMatrix t s (history t ω) r i * x.action s ω i
def rows (d : Input p) (x : Plan p) (ω : Path p) : Prop :=
  ∀ t, (∀ i : Fin (p.decision t), i.val < p.integers t → ∃ z : Int, x.action t ω i = (z : ℝ)) ∧
    (∀ r, (∑ i, d.resourceMatrix t (history t ω) r i * x.action t ω i) ≥ d.minimum t (history t ω) r) ∧
    ∀ r, (∑ i, d.stateMatrix t (history t ω) r i * x.action t ω i) + link d x ω t r = d.rhs t (history t ω) r
def pathCost (d : Input p) (x : Plan p) (ω : Path p) : ℝ :=
  ∑ t : T p, ∑ i, d.cost t (history t ω) i * x.action t ω i
def manuscript (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := (model p).accepts
  feasible := fun d x => adapted x ∧ (∀ᵐ ω ∂d.law, rows d x ω) ∧ Integrable (pathCost d x) d.law
  observe := fun _ x => x
  value := fun d x => ∫ ω, pathCost d x ω ∂d.law
  sense := .min

theorem pastEq (t : T p) (ω : Path p) : history t ω = past t ω := by
  funext s i
  have e : number s ≤ number t ↔ s ≤ t := Nat.succ_le_succ_iff
  simp only [history,past,e]
theorem information (x : Plan p) : adapted x ↔ policy x := by
  constructor
  · intro h t
    have k (ω : Path p) : x.action t ω = x.action t (past t ω) := by
      apply (h t).1
      intro s hs
      funext i
      have le : s ≤ t := Nat.le_of_succ_le_succ hs
      simp [past,le]
    refine ⟨k,fun i => ?_⟩
    simp only [← k]; exact (h t).2 i
  · intro h t
    constructor
    · intro ω η same
      have eq : past t ω = past t η := by
        funext s i
        by_cases hs : s ≤ t
        · have a := same s (Nat.succ_le_succ hs)
          simp only [past,hs,if_true,a]
        · simp [past,hs]
      rw [(h t).1 ω,(h t).1 η,eq]
    · intro i
      have e := (h t).2 i
      simp only [← (h t).1] at e
      exact e
theorem initial (n : ℕ) (L : Fin n → ℝ) (d : Input p) (x : Plan p) (ω : Path p) (r : Fin (p.states 0)) :
    link d x ω 0 r = ∑ i, L i * 0 := by simp [link,number]
theorem previous (d : Input p) (x : Plan p) (ω : Path p) (t : T p) (r : Fin (p.states t)) :
    link d x ω t r = ∑ s : T p, if s.val+1=t.val then
      (∑ i, d.previousMatrix t s (past t ω) r i * x.action s ω i) else 0 := by
  unfold link
  split
  · rename_i h
    have z : t.val = 0 := by unfold number at h; omega
    simp [z]
  · rename_i h
    unfold number at h
    let u : T p := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    have step : u.val+1=t.val := by dsimp [u]; omega
    rw [Finset.sum_eq_single u]
    · simp only [step,if_true,pastEq]
    · intro s _ ne
      have off : s.val+1 ≠ t.val := by intro e; exact ne (Fin.ext (by omega))
      simp [off]
    · simp

theorem trajectory (d : Input p) (x : Plan p) (h : policy x) (ω : Path p) :
    rows d x ω ↔ ∀ t, stage d ω (fun s => x.action s (past s ω)) t (x.action t (past t ω)) := by
  have matchAction (s : T p) : x.action s (past s ω) = x.action s ω := ((h s).1 ω).symm
  simp only [rows,stage,localSet,Set.mem_setOf_eq,matchAction,previous,pastEq,ge_iff_le,and_assoc]
theorem cost (d : Input p) (x : Plan p) (h : policy x) : pathCost d x = total d x := by
  funext ω
  have matchAction (s : T p) : x.action s (past s ω) = x.action s ω := ((h s).1 ω).symm
  simp only [pathCost,total,matchAction,pastEq]
theorem constraints (d : Input p) (x : Plan p) (ok : (model p).accepts d) :
    (manuscript p).feasible d x ↔ (model p).feasible d x := by
  constructor
  · rintro ⟨a,r,_⟩
    have h := (information x).mp a
    exact ⟨h,r.mono fun ω e => (trajectory d x h ω).mp e⟩
  · intro y
    refine ⟨(information x).mpr y.1,y.2.mono (fun ω e => (trajectory d x y.1 ω).mpr e),?_⟩
    rw [cost d x y.1]
    exact ok.2.2.2.2.2.2.2.2 x y
def refGraph := model
def candGraph := manuscript
theorem operational (p : Parameter) : Equivalent (model p) (manuscript p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x h
    refine ⟨x,(constraints d x ok).mpr h,rfl,?_⟩
    dsimp only [model,manuscript]
    rw [cost d x h.1]
  · intro d ok x h
    have y := (constraints d x ok).mp h
    refine ⟨x,y,rfl,?_⟩
    dsimp only [model,manuscript]
    rw [cost d x y.1]
private abbrev p0 : GParam := ⟨0,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 2⟩
private def w0 : Path p0 := fun _ _ => 1
private def sign0 (i : Fin 2) : ℝ := if i.val = 0 then 1 else -1
private def d0 : GInput p0 := ⟨Measure.dirac w0,{w0},fun _ _ _ => 0,fun _ _ _ => 0,
  fun _ _ => sign0,fun _ _ _ _ => 0,fun _ _ _ _ _ => 0,fun _ _ r _ => sign0 r⟩
private def a0 : GPlan p0 := ⟨fun _ _ _ => 1⟩

private theorem point : {v : Fin 1 → ℝ | (∀ i : Fin 1, i.val < 0 → ∃ z : Int, v i = (z:ℝ)) ∧
    ∀ j : Fin 2, sign0 j ≤ ∑ i, sign0 j * v i} = {fun _ => 1} := by
  ext v
  simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  · intro h
    have lo := h.2 0
    have hi := h.2 1
    norm_num [sign0,Fin.sum_univ_succ] at lo hi
    funext i
    rw [Subsingleton.elim i 0]
    exact le_antisymm hi lo
  · rintro rfl
    simp [Fin.sum_univ_succ]

theorem legalData : (model p0).accepts d0 := by
    dsimp only [WholeReference.model]
    dsimp only [measurableData,localSet,stage,total]
    refine ⟨?_,rfl,fun _ => Nat.zero_le _,?_,?_,?_,?_,?_,?_⟩
    · exact Measure.dirac.isProbabilityMeasure
    · intro t
      exact ⟨fun _ => measurable_const,fun _ => ⟨measurable_const,fun _ => measurable_const⟩,
        fun _ _ _ _ => measurable_const,fun _ => ⟨measurable_const,fun _ => measurable_const⟩⟩
    · intro w
      change w = w0 ↔ _
      constructor
      · rintro rfl U hu hw
        simp [d0,Measure.dirac_apply' _ hu.measurableSet,hw]
      · intro h
        by_contra ne
        have hz := h {w0}ᶜ isClosed_singleton.isOpen_compl ne
        exact hz (by simp [d0])
    · rintro w hw
      change w = w0 at hw
      subst w
      exact fun _ => rfl
    · intro t
      dsimp only [d0,p0,D]
      rw [point]
      exact ⟨Filter.eventually_of_forall (fun _ => isCompact_singleton),integrable_const _⟩
    · intro w _ t y _
      refine ⟨fun _ => 1,?_,fun i => Fin.elim0 i⟩
      simp [d0,p0,D,Fin.sum_univ_succ]
    · intro x hx
      have eq : total d0 x = fun _ => 0 := by funext w; simp [total,d0]
      rw [eq]
      change Integrable (fun _ => (0:ℝ)) (Measure.dirac w0)
      exact integrable_const _
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
    intro h
    refine PlanGraph.refOnly (a := model p0) (b := submitted p0)
      d0 a0 legalData ?_ ?_ (h p0)
    · dsimp only [ WholeReference.model]
      dsimp only [feasiblePolicy,policy,stage,localSet]
      refine ⟨fun _ => ⟨fun _ => rfl,fun _ => measurable_const⟩,
          Filter.eventually_of_forall fun w t => ⟨?_,fun i => Fin.elim0 i⟩⟩
      simp [d0,p0,D,a0,Fin.sum_univ_succ]
    · rintro ⟨y,hy,hp,hv⟩
      change y = a0 at hp
      subst y
      exact one_ne_zero (hy.1 0 rfl w0 (Set.mem_singleton _) 0)

end
end PolicyStages
#print axioms PolicyStages.information
#print axioms PolicyStages.initial
#print axioms PolicyStages.previous
#print axioms PolicyStages.trajectory
#print axioms PolicyStages.cost
#print axioms PolicyStages.constraints
#print axioms PolicyStages.operational
#print axioms PolicyStages.legalData
#print axioms PolicyStages.separation
