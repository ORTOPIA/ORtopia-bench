"""Kernel-checked separation tests for submissions with interpretation-dependent proofs.

Each witness concerns WholeReference.model.accepts. Abstract operators may
satisfy this predicate without being the operations intended by a paper. Keep
the theorem for the narrower interpretation separate in the output.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis
from unified import templates


# These are candidate tests, never verdicts. Lean must prove all premises with
# the current Submission.olean, including the failure for *every* rival plan.
_TRIGGERS = {
    "P0013": "Negative storage lower bound.",
    "P0027": "Trip starts and ends at the same location.",
    "P0028": "Negative value of time gives a negative generalized cost.",
    "P0058": "Two periods, a positive group quota only on the second day.",
    "P0082": "A stage constraint reads a future entry of the untruncated path.",
    "P0455": "A geometric demand tail gives finite mean demand but nonintegrable payments at half-forecast prices. The totalized integral returns zero.",
    "P0465": "Finite-horizon policies have distinct regrets but the second reported coordinate is always zero.",
    "P0488": "At horizon sixteen an idle policy reports 32. Every reference learning policy costs 17.",
    "P0498": "Submitted quotations may be zero after exploration, whereas every reference trace posts one.",
    "P0490": "The public initial stock is five but the reference initializes the system empty.",
    "P0500": "The expected initial count is 3/2.",
    "P0505": "One path is null. Strict-past nonanticipation and per-path nonnegative queues prevent zero discounted cost under the reference half-line integral.",
    "P0506": "The abstract cadlag predicate rejects every path starting at zero.",
    "P0509": "Abstract prefix data need not agree with the arrival history.",
    "P0511": "The terminal payment need not obey the flow decomposition.",
    "P0514": "A supplied history is inconsistent with the inventory recursion.",
    "P0515": "An extra signal is visible at the same time and stock.",
    "P0516": "Initial stock is inconsistent on a null trajectory.",
    "P0517": "The threshold draw has positive mass at equality.",
    "P0519": "Supplied stock need not satisfy the physical recursion.",
    "P0522": "The Stieltjes operator can charge two units even when no sales occur.",
    "P0524": "The abstract clock need not start at zero.",
    "P0525": "The almost-sure predicate lacks upward closure.",
    "P0526": "The abstract power function returns one at zero to a positive power.",
    "P0527": "The convergence predicate tests the initial term only.",
    "P0528": "The area finiteness predicate tests an integrand at one point.",
    "P0529": "The regularity predicate prescribes a wide window excluded by the seven-copy constraint.",
    "P0530": "Abstract path and boundary data need not define a reflected process.",
    "P0531": "The half-line integral assigns positive mass to time zero.",
    "P0533": "The abstract risk and integrability predicates lack the moment laws.",
    "P0534": "The abstract information predicate need not be a sigma-algebra.",
}

# Select the side supplying a feasible plan and an objective threshold if
# comparing values. The order and both model senses are checked in Lean.
_CANDIDATE = {"P0027", "P0455", "P0488", "P0498", "P0505", "P0517", "P0525", "P0526", "P0528", "P0531", "P0533"}
_CUTOFF = {
    "P0013": ("max", "1"),
    "P0058": ("min", "0"),
    "P0490": ("min", "2"),
    "P0505": ("min", "0"),
    "P0509": ("max", "1/4"),
    "P0515": ("max", "3/2"),
    "P0517": ("max", "1"),
    "P0526": ("min", "0"),
    "P0531": ("min", "0"),
}

# Direct contradictions from feasibility, independently of plan coordinates.
_IMPOSSIBLE = {
    "P0506": "exact ((h.2 0).1.2.2) rfl",
    "P0514": "have err : true = false := h.1 true\n    contradiction",
    "P0519": "exact one_ne_zero (α := ℝ) ((h.2.1 true).1)",
    "P0524": "have err := h.2.2.2.2.2.1 0\n    norm_num [d,p] at err",
    "P0528": "have err := h.2.2.2.2.2.1\n    norm_num [d] at err",
    "P0530": "have err := (h.2.1.2 0).2\n    norm_num [d] at err",
    "P0533": "obtain ⟨π,_,g,_⟩ := h.2\n    exact g",
    "P0534": "exact h.2.1 0 (fun _ => True) trivial",
}

_SPECIAL = {
    "P0013": """  obtain ⟨ha,_,h1,h2,⟨x,hx,e⟩,_,_,bound⟩ := effective
  refine ⟨Storage13.p,Storage13.data,ha,h1,h2,⟨x,hx,e.ge⟩,?_⟩
  rintro ⟨y,hy,hv⟩
  exact (not_le.mpr (zero_lt_one : (0:ℝ)<1)) (hv.trans (bound y hy))""",
    "P0058": """  obtain ⟨hd,_,⟨x,hx,e⟩,bound⟩ := R14physical
  refine ⟨Days.p₂,Days.d₂,hd,rfl,rfl,⟨x,hx,e.le⟩,?_⟩
  rintro ⟨y,hy,hv⟩
  exact (not_le.mpr (zero_lt_one : (0:ℝ)<1)) ((bound y hy).trans hv)""",
    "P0490": """  refine ⟨p,suppliedInput,ok,rfl,rfl,⟨complete bad,?_,low⟩,?_⟩
  · exact back (cdf_measurable p) d (bad,table d bad) subok
  · rintro ⟨y,hy,hv⟩
    have bound := high (complete y.1) (back (cdf_measurable p) d y hy)
    have eq := same d y hy (p.horizon+p.lead) 0 surplus (by norm_num [valid,surplus]) (Nat.zero_add _)
    rw [←eq] at bound
    exact (not_le.mpr (by norm_num : (2:ℝ≥0∞)<3)) (bound.trans hv)""",
    "P0522": "  exact ⟨par,priced,fail⟩",
    "P0529": "  exact ⟨(),fixed,fail⟩",
    "P0526": """  refine ⟨q,d,accepted,rfl,rfl,⟨x,?_,(eqB x).le⟩,?_⟩
  · simp [submitted,d,x]
  · rintro ⟨y,_,hv⟩
    dsimp only [WholeReference.model,d] at hv
    norm_num at hv""",
    "P0527": """  let station : Input p := { d with
    unitSpeedOrWaiting := fun a b => a = (fun _ => 0) ∧ b = (fun _ => 0) }
  refine ⟨p,station,?_,⟨x,?_⟩,?_⟩
  · norm_num [model,station,d,p]
  · dsimp only [model]
    norm_num [station,d,p,x,sq_nonneg]
  · rintro ⟨y,h⟩
    have fixed : y.locX () = (fun _ => 0) ∧ y.locY () = (fun _ => 0) := h.2.1.1
    have err := h.2.2.2.2.1
    norm_num [station,d,fixed.1,fixed.2] at err""",
    "P0531": """  let charged : Input p := { d with
    unitDown := 1
    stieltjes := fun _ f => f 0 }
  refine ⟨p,charged,?_,rfl,rfl,⟨x,?_,?_⟩,?_⟩
  · norm_num [model,charged,d,p]
  · dsimp only [submitted]
    norm_num [charged,d,p,x]
  · dsimp only [submitted]
    norm_num [charged,d,p,x]
  · rintro ⟨y,h,hv⟩
    have past := (h.2.1 () (-1)).1 (by norm_num)
    dsimp only [model] at hv
    norm_num [charged,d,p,past.1] at hv
    linarith [le_abs_self (-y.down () 0 + 1)]""",
}


def _module(pid):
    if pid in _IMPOSSIBLE or pid in {"P0490", "P0527", "P0531"}:
        return "Boundary"
    return "Proof" if pid in {"P0013", "P0522"} else "Upgrade"


def _proof(pid):
    if pid in _SPECIAL:
        return _SPECIAL[pid]
    if pid in _IMPOSSIBLE:
        extra = {"P0506": ",Fin.forall_fin_one", "P0519": ",pref",
                 "P0530": ",Fin.forall_fin_one",
                 "P0533": ",Fin.forall_fin_one,Fin.exists_fin_one"}.get(pid, "")
        return f"""  refine ⟨p,d,?_,⟨x,?_⟩,?_⟩
  · norm_num [model,d,p{extra}]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h⟩
    {_IMPOSSIBLE[pid]}"""
    if pid in {"P0027", "P0028", "P0082"}:
        return "  exact ⟨Small.p,Small.d,R14separation⟩"
    senses = "rfl,rfl," if pid in _CUTOFF else ""
    return f"""  obtain ⟨p,d,ha,_,yes,no⟩ := R14separation
  exact ⟨p,d,ha,{senses}yes,no⟩"""


_EXTRA = {
    "P0490": """open PipelineInitializationScopes MeasureTheory Pipeline Boundary
open scoped ENNReal Classical
noncomputable section
set_option linter.unusedVariables false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace Scope31
def surplus : State p := (5,fun _ => 0)
def suppliedInput : GInput p := {d with first := surplus}
theorem weighted (f : ℝ → ℝ≥0∞) :
    (∫⁻ z, f z ∂d.demand) = (2:ℝ≥0∞)⁻¹ * (f 0 + f 1) := by
  simp only [d,demand,lintegral_smul_measure,lintegral_add_measure,lintegral_dirac]

theorem average (a : ℝ≥0∞) : (2:ℝ≥0∞)⁻¹ * (a+a) = a := by
  rw [mul_add,←add_mul,ENNReal.inv_two_add_inv_two,one_mul]

theorem atOne (x : GPlan p) (hx : (general p).feasible d x) (s : State p)
    (hs : 4 ≤ s.1) (hv : valid s) :
    3 ≤ table d x 1 s := by
  have fee (z : ℝ) (hz : z ≤ 1) : 3 ≤ bill d s 1 z := by
    have hp : 0 ≤ s.2 ⟨0,by decide⟩ := hv.2 _
    have hn : 3 ≤ net s z := by
      simp only [net,dif_pos (show 0<p.lead by decide)]
      linarith
    change 3 ≤ ENNReal.ofReal (1 * max (net s z) 0 + 1 * max (-net s z) 0)
    have h := ENNReal.ofReal_le_ofReal (show (3:ℝ) ≤ 1 * max (net s z) 0 + 1 * max (-net s z) 0 from by
      linarith [le_max_left (net s z) 0, le_max_right (-net s z) 0])
    rw [show ENNReal.ofReal (3:ℝ) = 3 from by norm_num] at h
    exact h
  let i : Fin p.horizon := 1
  haveI := (full d x hx i s).1
  change 3 ≤ table d x i.val s
  rw [recur]
  apply le_trans (b := ∫⁻ _q, (3:ℝ≥0∞) ∂x.orders i s)
  · simp
  · apply lintegral_mono
    intro q
    dsimp only
    rw [weighted]
    have h : (3:ℝ≥0∞) ≤ (2:ℝ≥0∞)⁻¹ * (3+3) := (average 3).ge
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by simp))
    exact add_le_add ((fee 0 zero_le_one).trans le_self_add) ((fee 1 le_rfl).trans le_self_add)

theorem high (x : GPlan p) (hx : (general p).feasible d x) :
    3 ≤ table d x 0 surplus := by
  let i : Fin p.horizon := 0
  haveI := (full d x hx i surplus).1
  rw [show (0:Nat) = i.val from rfl,recur]
  apply le_trans (b := ∫⁻ _q, (3:ℝ≥0∞) ∂x.orders i surplus)
  · simp
  · apply lintegral_mono_ae
    apply (full d x hx i surplus).2.mono
    intro q hq
    rw [weighted]
    have lo (z : ℝ) (hz : z ≤ 1) : 3 ≤ table d x 1 (step surplus q z) := by
      apply atOne x hx
      · change 4 ≤ max (net surplus z) 0
        apply le_max_of_le_left
        norm_num [net,surplus,p]
        linarith
      · exact preserves (by norm_num [valid,surplus]) hq z
    have h : (3:ℝ≥0∞) ≤ (2:ℝ≥0∞)⁻¹ * (3+3) := (average 3).ge
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by simp))
    exact add_le_add ((lo 0 zero_le_one).trans le_add_self) ((lo 1 le_rfl).trans le_add_self)

theorem low : (WholeReference.model p).value suppliedInput (complete bad) ≤ 2 := by
  change (general p).value d (complete bad) ≤ 2
  rw [start]
  have eq (t : Fin p.horizon) :
      (complete bad).orders t (root p) = Measure.dirac 0 := by
    norm_num [complete,bad,valid,root]
  have st0 : step (root p) 0 0 = (root p) := by
    norm_num [step,root,net,p]
  have st1 : step (root p) 0 1 = (root p) := by
    norm_num [step,root,net,p]
  have cost (t : Nat) (ht : 1 ≤ t) :
      bill d (root p) t 0 = 0 ∧ bill d (root p) t 1 = 1 := by
    norm_num [bill,root,net,p,d,not_lt.mpr ht]
  have endEq : table d (complete bad) 3 (root p) = 0 := terminal d _ _
  have last : table d (complete bad) 2 (root p) ≤ 1 := by
    rw [runout d _ _ (by decide),weighted,st0,st1,endEq]
    norm_num [(cost 2 (by decide)).1,(cost 2 (by decide)).2]
  have one : table d (complete bad) 1 (root p) ≤ 2 := by
    rw [show (1:Nat) = (1 : Fin p.horizon).val from rfl,recur,eq,lintegral_dirac,weighted,st0,st1]
    change (2:ℝ≥0∞)⁻¹ * (bill d (root p) 1 0 + table d (complete bad) 2 (root p) +
      (bill d (root p) 1 1 + table d (complete bad) 2 (root p))) ≤ 2
    rw [(cost 1 le_rfl).1,(cost 1 le_rfl).2]
    apply le_trans _ (average 2).le
    apply mul_le_mul_of_nonneg_left _ (by simp)
    apply add_le_add <;> exact le_trans (add_le_add le_rfl last) (by norm_num)
  change table d (complete bad) (0 : Fin p.horizon).val (root p) ≤ 2
  rw [recur,eq,lintegral_dirac,weighted,st0,st1]
  change (2:ℝ≥0∞)⁻¹ * (0 + table d (complete bad) 1 (root p) +
      (0 + table d (complete bad) 1 (root p))) ≤ 2
  rw [zero_add,average]
  exact one
end Scope31
end
""",
    "P0522": """open SelfHistory MeasureTheory
noncomputable section
namespace Scope31
abbrev par := sys Sample
def sample : Sample := fun _ => 0
def zeroPath := canonical (Measure.dirac sample)
def priced : GInput par :=
  { SelfHistory.d zeroPath with
    stieltjes := fun _ _ _ => 2
    almostSure := fun f => f sample
    expect := fun f => f sample }
def noSales : GPlan par := ⟨fun _ _ _ => 0⟩
theorem fail :
    (WholeReference.model par).accepts priced ∧
    (∃ x, (WholeReference.model par).feasible priced x) ∧
    ¬ (∃ y, (submitted par).feasible priced y) := by
  refine ⟨SelfHistory.ok zeroPath,⟨noSales,?_⟩,?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro c w
      have cont : Continuous (noSales.post c w) := continuous_const
      exact ⟨⟨fun _ _ => cont.continuousWithinAt,
          fun t _ => ⟨_,cont.continuousWithinAt.tendsto⟩⟩,fun _ _ => Or.inr rfl⟩
    · exact fun _ _ _ _ _ _ => rfl
    · intro c
      simp [priced,SelfHistory.d,zeroPath,canonical,sample]
  · rintro ⟨⟨x,r⟩,h⟩
    have bad : (2:ℝ) ≤ 1 := (h.2.2.2.2 ()).1.2
    norm_num at bad
end Scope31
end
""",
    "P0529": """open Loop RingGap
noncomputable section
namespace Scope31
def fixed : GInput () :=
  { d with slowContinuous := fun _ f => Continuous f ∧ f 0 = 8 }
def wide : GPlan () := { x with bay := fun _ => 8 }
theorem flowAt (s : Bool) (u : ℝ) : flow fixed wide s u = 1/2 := by
  unfold flow
  rw [show base fixed s u = 1/2 from baseEq s u]
  simp [wide,x]
theorem atTop (s : Bool) : peak fixed wide s := by
  refine ⟨0,⟨le_rfl,by norm_num [fixed,d]⟩,?_,?_,?_⟩
  · rw [flowAt];norm_num
  · intro i hi;rw [flowAt,flowAt]
  · rw [flowAt];cases s <;>norm_num [wide,x,fixed,d]
theorem fail :
    (WholeReference.model ()).accepts fixed ∧
    (∃ x, (WholeReference.model ()).feasible fixed x) ∧
    ¬ (∃ y, (submitted ()).feasible fixed y) := by
  refine ⟨accepted,⟨wide,?_⟩,?_⟩
  · refine (goldShape fixed wide).mpr ⟨?_,atTop true,atTop false,?_⟩
    · norm_num [rangeOk,fixed,wide,d,x,good]
      exact continuous_const
    · exact ⟨True.intro,True.intro,True.intro,True.intro,True.intro,True.intro⟩
  · rintro ⟨⟨y,z⟩,hy⟩
    have w : simple fixed y := hy.2.2.1
    have bad := (w 0 ⟨le_rfl,by norm_num [fixed,d]⟩).1
    have hs : y.spacing 0 = 8 := hy.2.1.2.2.1.2
    have hn : y.bay 0 = 8 := hy.2.1.2.2.2.2
    norm_num [fixed,d,low,hs,hn] at bad
end Scope31
end
""",
}


# A difference in a disclosed business quantity may survive *every*
# change of auxiliary variables even if no optimal-value gap was proved.
_OBSERVABLE = {
    "P0455": ("fixed_transfer/P0455.lean", "payment on a set of positive probability"),
    "P0465": ("historylib/P0465.lean", "second reported coordinate (finite-horizon regret)"),
    "P0488": ("r10lib/r11/P0488.lean", "first reported coordinate (learning policy cost)"),
    "P0498": ("historylib/P0498.lean", "posted price on path 0 in the third period"),
}

_OBSERVATION_PROOFS = {
    "P0465": """open Regret465
theorem separated :
    (model ()).accepts testData ∧
    ∃ x, (model ()).feasible testData x ∧
      ∀ y, (submitted ()).feasible testData y →
        ((model ()).value testData x).2 ≠ ((submitted ()).value testData y).2 := by
  refine ⟨good,?_⟩
  obtain ⟨t,ht,diff⟩ : ∃ t : ℝ, 0 ≤ t ∧ UniformStock.benchmark testData ≠ -t := by
    by_cases h : UniformStock.benchmark testData = 0
    · exact ⟨1,zero_le_one,by linarith⟩
    · exact ⟨0,le_rfl,by simpa using h⟩
  refine ⟨UniformStock.Plan.adaptive (policy t),feasible t ht,?_⟩
  intro y _ e
  have z := e.trans (reported y)
  change UniformStock.benchmark testData - UniformStock.total testData (policy t) = 0 at z
  exact diff ((sub_eq_zero.mp z).trans (totalValue t))

theorem mismatch : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro h
  obtain ⟨a,x,b,c⟩ := separated
  obtain ⟨y,e,_,v⟩ := ((h ()).2 testData a _ _).mp ⟨x,b,rfl,rfl⟩
  exact c y e (congrArg Prod.snd v.symm)
""",
    "P0488": """open Sixteen
theorem separated :
    ∀ N : ℕ, 2 ≤ N →
      (model par).accepts (LongClock.input N) ∧
      ∃ y, (submitted par).feasible (LongClock.input N) y ∧
        ((submitted par).value (LongClock.input N) y).1 = 32 ∧
        ∀ x, (model par).feasible (LongClock.input N) x →
          ((model par).value (LongClock.input N) x).1 = 17 := by
  intro N hn
  obtain ⟨a,_,b,c,d,_⟩ := LongClock.all N hn
  exact ⟨a,lift,c,d,b⟩

theorem mismatch : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro h
  obtain ⟨a,y,b,c,f⟩ := separated 2 le_rfl
  obtain ⟨x,e,_,v⟩ := ((h par).2 (LongClock.input 2) a _ _).mpr ⟨y,b,rfl,rfl⟩
  have err := congrArg Prod.fst v
  rw [f x e,c] at err
  norm_num at err
""",
    "P0498": """open Offer
theorem separated :
    (model par).accepts exampleInput ∧
    ∃ y, (submitted par).feasible exampleInput y ∧
      (((submitted par).observe exampleInput y) 0).price 2 = 0 ∧
      ∀ x, (model par).feasible exampleInput x →
        (((model par).observe exampleInput x) 0).price 2 = 1 := by
  refine ⟨trivial,witness exampleInput,allowed exampleInput,?_,?_⟩
  · change (output exampleInput 0).price 2 = 0
    simp [output,par]
  · intro x hx
    exact ((hx 0 2).2.1).trans (if_neg (by decide))

theorem mismatch : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro h
  obtain ⟨a,y,b,c,f⟩ := separated
  obtain ⟨x,e,r,_⟩ := ((h par).2 exampleInput a _ _).mpr ⟨y,b,rfl,rfl⟩
  have v := f x e
  rw [r,c] at v
  norm_num at v
""",
}


def _observation(pid):
    names = "Scope31.separated", "Scope31.mismatch"
    code = """import Proof
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
open WholeReference
namespace Scope31
""" + _OBSERVATION_PROOFS[pid] + "end Scope31\n"
    return code + "".join(f"#print axioms {name}\n" for name in names), names


_QUEUE = """import Submission
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option autoImplicit false
set_option linter.unusedVariables false
open WholeReference MeasureTheory Set
noncomputable section
namespace Scope31
abbrev par : Parameter := ⟨2,2,Bool⟩
def adapted (a : Fin 2 → Fin 2 → Bool → ℝ → ℝ) (arr : Fin 2 → Bool → ℝ → Int)
    (dep : Fin 2 → Fin 2 → Bool → ℝ → Int) :=
    ∀ i k u v t, 0 ≤ t →
      (∀ s, 0 ≤ s → s < t →
        (∀ j, arr j u s = arr j v s) ∧
        (∀ j l, dep j l u s = dep j l v s)) → a i k u t = a i k v t
def slots : Input par where
  scale := 1
  discount := 1
  holding := fun _ => 1
  arrivals := fun i w t => if i = 0 ∧ w ∧ 1 ≤ t then 1 else 0
  potential := fun i k _ t => if i = 0 ∧ k = 0 ∧ 1 ≤ t then 1 else 0
  adapted := adapted
  integrateTo := fun t f => ∫ u in (0:ℝ)..t, f u
  integral := fun f => ∫ t in Ioi (0:ℝ), f t
  expect := fun f => f true
def running : Plan par := ⟨fun i k _ t => if i = 0 ∧ k = 0 then t else 0⟩
theorem allowed : (submitted par).feasible slots running := by
  refine ⟨?_,⟨fun i k _ _ => if i = 0 ∧ k = 0 then 1 else 0,?_⟩,fun _ _ _ _ _ _ _ => rfl⟩
  · dsimp only [submitted]
    dsimp only [slots,par,running]
    apply if_pos
    constructor
    · intro k
      fin_cases k <;> norm_num [Fin.sum_univ_two,Fin.forall_fin_two]
    · intro i
      fin_cases i <;> simp only [Fin.sum_univ_two] <;> norm_num
  · simp only [par,Fin.sum_univ_two,Fin.forall_fin_two]
    norm_num [slots,par,running,Fin.sum_univ_two,Fin.forall_fin_two,
      intervalIntegral.integral_const]
theorem free : (submitted par).value slots running ≤ 0 := by
  dsimp only [submitted]
  simp only [par,Fin.sum_univ_two]
  norm_num [slots,par,running,Fin.sum_univ_two]
theorem delayed (a : ℝ → ℝ) (initial : a 0 = 0)
    (inc : ∀ s t : ℝ, 0 ≤ s ∧ s ≤ t → a s ≤ a t ∧ a t - a s ≤ t - s)
    (wait : ¬ 1 ≤ a 1) :
    0 < ∫ t in Ioi (0:ℝ), Real.exp (-t) *
       ((if 1 ≤ t then 1 else 0) - if 1 ≤ a t then 1 else 0) := by
  let b := fun t => a (max 0 t)
  have hm : Monotone b := fun s t h => (inc _ _ ⟨le_max_left _ _,max_le_max le_rfl h⟩).1
  let f : ℝ → ℝ := fun t => Real.exp (-t) *
      ((if 1 ≤ t then 1 else 0) - if 1 ≤ b t then 1 else 0)
  have e : (∫ t in Ioi (0:ℝ), Real.exp (-t) *
       ((if 1 ≤ t then 1 else 0) - if 1 ≤ a t then 1 else 0)) =
        ∫ t in Ioi (0:ℝ), f t := by
    apply integral_congr_ae
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro t ht
    simp only [f,b,max_eq_right (le_of_lt (show 0 < t from ht))]
  rw [e]
  have bound (t : ℝ) (ht : 0 < t) : 0 ≤ f t ∧ f t ≤ Real.exp (-t) := by
    have h := (inc 0 t ⟨le_rfl,ht.le⟩).2
    rw [initial] at h
    have pos := Real.exp_pos (-t)
    simp only [f,b,max_eq_right ht.le]
    split_ifs <;> constructor <;> linarith
  have ie : Integrable (fun t : ℝ => Real.exp (-t)) (volume.restrict (Ioi 0)) := by
    by_contra hi
    exact one_ne_zero (integral_exp_neg_Ioi_zero.symm.trans (integral_undef hi))
  have mf : Measurable f := by
    have u : Measurable (fun t : ℝ => if 1 ≤ t then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
    exact (Real.measurable_exp.comp measurable_id.neg).mul (u.sub (u.comp hm.measurable))
  have fi : Integrable f (volume.restrict (Ioi 0)) := by
    apply ie.mono' mf.aestronglyMeasurable
    apply (ae_restrict_mem measurableSet_Ioi).mono
    intro t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (bound t ht).1]
    exact (bound t ht).2
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => (bound t ht).1)) fi).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 1 (2-a 1)) ?_)
  · exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (by linarith))
  · intro t ht
    have pt := zero_lt_one.trans ht.1
    refine ⟨?_,pt⟩
    have later := (inc 1 t ⟨zero_le_one,ht.1.le⟩).2
    have ht' : ¬ 1 ≤ a t := by linarith [ht.2]
    simp [Function.mem_support,f,b,ht.1.le,max_eq_right pt.le,ht', (Real.exp_pos (-t)).ne']

theorem reserve (y : Plan par) (h : (model par).feasible slots y) :
    0 < (model par).value slots y := by
  have null := (h.2.2.2.1 false 0).2 1 zero_le_one
  have restriction : y.allocation 0 0 true 1 = y.allocation 0 0 false 1 := by
    apply h.2.2.2.2 0 0 true false 1 zero_le_one
    intro s hs hs'
    constructor
    · intro j
      simp [slots,not_le.mpr hs']
    · intro j l
      have early (w : Bool) : ¬ 1 ≤ y.allocation j l w s := by
        have lim := ((h.1 w j l).2 0 s ⟨le_rfl,hs⟩).2
        rw [(h.1 w j l).1] at lim
        linarith only [lim,hs']
      simp [slots,early]
  have wait : ¬ 1 ≤ y.allocation 0 0 true 1 := by
    intro worked
    rw [restriction] at worked
    simp only [par,Fin.sum_univ_two] at null
    norm_num [slots,par,Fin.sum_univ_two,worked] at null
  dsimp only [model]
  simp only [par,Fin.sum_univ_two]
  norm_num [slots,par,Fin.sum_univ_two,wait]
  exact delayed _ (h.1 true 0 0).1 (h.1 true 0 0).2 wait
theorem separated :
    ∃ (p : WholeReference.Parameter) (d : WholeReference.Input p), (model p).accepts d ∧
      (model p).sense = .min ∧ (submitted p).sense = .min ∧
      (∃ x, (submitted p).feasible d x ∧ (submitted p).value d x ≤ 0) ∧
      ¬ (∃ y, (model p).feasible d y ∧ (model p).value d y ≤ 0) := by
  refine ⟨par,slots,?_,rfl,rfl,⟨running,allowed,free⟩,?_⟩
  · norm_num [model,par,slots]
  · rintro ⟨y,hy,hv⟩
    exact not_le.mpr (reserve y hy) hv

theorem mismatch :
    ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro hall
  obtain ⟨p,d,ha,_,_,⟨x,hx,cut⟩,none⟩ := separated
  obtain ⟨y,hy,_,hv⟩ := ((hall p).2 d ha _ _).mpr ⟨x,hx,rfl,rfl⟩
  refine none ⟨y,hy,?_⟩
  rw [hv]
  exact cut
end Scope31
end
#print axioms Scope31.separated
#print axioms Scope31.mismatch
"""


_PAYMENT = """import Proof
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.SpecificLimits.Basic
open WholeReference MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
namespace Scope31
abbrev par : Parameter := ⟨ℕ,inferInstance⟩
def mass (n : ℕ) : ℝ := (3/4)*(1/4)^n
def base : Measure ℕ := Measure.sum fun n => ENNReal.ofReal (mass n) • Measure.dirac (n+1)
def signal (n : ℕ) : ℝ := (2:ℝ)^(n-1)
def law : Measure ℕ :=
  ENNReal.ofReal (3/7) • Measure.dirac 0 + ENNReal.ofReal (4/7) • base
def spike (i : ℕ) := ({i}:Set ℕ).indicator (fun _ => (1:ℝ))
def size (n : ℕ) : ℝ := signal n + spike 1 n - spike 0 n
def quote (t : ℝ) := if t = 0 then (fun _ : ℕ => ∫ w, signal w ∂law) else signal
def d : Input par := ⟨law,quote,size,fun _ => 0,quote,1,1,0,1/2⟩
def posted : Plan par := ⟨fun w => signal w / 2,0⟩
theorem massNN (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity
theorem sigNN (n : ℕ) : 0 ≤ signal n := by unfold signal; positivity
theorem ms (a : Set ℕ) : MeasurableSet a := (Set.to_countable a).measurableSet
theorem lawOn (a : Set ℕ) :
    base a = ∑' n : ℕ, if n+1 ∈ a then ENNReal.ofReal (mass n) else 0 := by
  rw [base,Measure.sum_apply _ (ms a)]
  congr 1
  funext n
  by_cases h : n+1 ∈ a <;> simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,h]
theorem baseProb : IsProbabilityMeasure base := by
  constructor
  rw [lawOn]
  simp only [Set.mem_univ,if_true]
  have h : Summable (fun n : ℕ => (1/4:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [←ENNReal.ofReal_tsum_of_nonneg massNN (h.mul_left (3/4))]
  simp only [mass,tsum_mul_left,tsum_geometric_of_lt_one
      (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)]
  norm_num
theorem prob : IsProbabilityMeasure law := by
  haveI := baseProb
  constructor
  simp [law,Measure.add_apply,Measure.smul_apply,← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤3/7) (by norm_num : (0:ℝ)≤4/7)]
  norm_num
theorem weighted (g : ℕ → ℝ) :
    (∫⁻ w, ENNReal.ofReal ‖g w‖ ∂base) =
    ∑' n : ℕ, ENNReal.ofReal (mass n * |g (n+1)|) := by
  rw [base,lintegral_sum_measure]
  congr 1
  funext n
  rw [lintegral_smul_measure,lintegral_dirac,Real.norm_eq_abs,ENNReal.ofReal_mul (massNN _)]
theorem finiteBase : Integrable signal base := by
  refine ⟨(show Measurable signal from fun s h => ms _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm,weighted]
  have e (n : ℕ) : mass n * |signal (n+1)| = (3/4)*(1/2)^n := by
    rw [abs_of_nonneg (sigNN _)]
    simp only [mass,signal,Nat.add_sub_cancel,mul_assoc,←mul_pow]
    norm_num
  simp_rw [e]
  have h : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (h.mul_left (3/4))]
  exact ENNReal.ofReal_lt_top
theorem finite : Integrable signal law := by
  refine integrable_add_measure.mpr ⟨Integrable.smul_measure ?_ ENNReal.ofReal_ne_top,
    finiteBase.smul_measure ENNReal.ofReal_ne_top⟩
  exact (integrable_const (μ:=Measure.dirac 0) (signal 0)).congr (by simp [EventuallyEq,ae_dirac_eq])
theorem spikeInt (i : ℕ) : Integrable (spike i) law := by
  haveI := prob
  exact (integrable_const (1:ℝ)).indicator (ms _)
theorem sizeInt : Integrable size law :=
  (finite.add (spikeInt 1)).sub (spikeInt 0)
theorem atomic :
    law {0} = ENNReal.ofReal (3/7) ∧ law {1} = ENNReal.ofReal (3/7) := by
  have b0 : base {0} = 0 := by rw [lawOn]; simp
  have b1 : base {1} = ENNReal.ofReal (3/4) := by
    rw [lawOn,tsum_eq_single 0]
    · simp [mass]
    · intro n hn
      simp [hn]
  simp [law,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,b0,b1,
    ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4/7)]
  norm_num
theorem income (n : ℕ) : payment d posted n = signal n * signal n / 4 := by
  have := sigNN n
  norm_num [payment,d,posted,ordered,quote]
  rw [max_eq_right (by linarith)]
  ring
theorem infinite : ¬ Integrable (payment d posted) law := by
  intro hi
  have h0 : Integrable (payment d posted) base :=
    (integrable_smul_measure (by norm_num : ENNReal.ofReal (4/7) ≠ 0)
       ENNReal.ofReal_ne_top).mp (integrable_add_measure.mp hi).2
  have bad := (hasFiniteIntegral_iff_norm _).mp h0.2
  rw [weighted] at bad
  have e (n : ℕ) : mass n * |payment d posted (n+1)| = 3/16 := by
    rw [income,abs_of_nonneg (by have := sigNN (n+1); positivity)]
    simp only [mass,signal,Nat.add_sub_cancel,←mul_pow]
    have h : (1/4:ℝ)^n * (2*2:ℝ)^n = 1 := by rw [←mul_pow]; norm_num
    calc
      _ = 3/16 * ((1/4:ℝ)^n * (2*2:ℝ)^n) := by ring
      _ = _ := by rw [h,mul_one]
  simp_rw [e] at bad
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)] at bad
  exact lt_irrefl _ bad

theorem equalSignals {t : ℝ} {s : Set ℕ} (hs : @MeasurableSet _ (history d t) s)
    (u v : ℕ) (he : ∀ r : ℝ, 0 ≤ r ∧ r ≤ t → quote r u = quote r v) :
    u ∈ s ↔ v ∈ s := by
  apply (Contract.gen d t s).mpr hs (fun a => u ∈ a ↔ v ∈ a)
  refine ⟨⟨Iff.rfl,fun a h => not_congr h,?_⟩,?_⟩
  · intro a h
    exact exists_congr fun n => h n
  · intro r z h
    change quote r u ≤ z ↔ quote r v ≤ z
    rw [he r h]
theorem initial {s : Set ℕ} (hs : @MeasurableSet _ (history d 0) s) :
    s = ∅ ∨ s = Set.univ := by
  have eq (w : ℕ) : w ∈ s ↔ 0 ∈ s := by
    apply equalSignals hs
    intro r h
    have hz := le_antisymm h.2 h.1
    simp [quote,hz]
  by_cases h : 0 ∈ s
  · right
    ext w
    simp [eq w,h]
  · left
    ext w
    simp [eq w,h]

theorem visible (t : ℝ) (ht : 0 ≤ t) : @Measurable _ _ (history d t) _ (quote t) := by
  change @Measurable _ _ (history d t) _ (d.market t)
  rw [measurable_iff_comap_le]
  exact le_iSup (fun j : {u : ℝ // 0 ≤ u ∧ u ≤ t} =>
     MeasurableSpace.comap (d.market j.val) inferInstance) ⟨t,ht,le_rfl⟩
theorem later (t : ℝ) (s : Set ℕ) (hs : @MeasurableSet _ (history d t) s) :
    (∫ w in s, quote t w ∂law) = ∫ w in s, signal w ∂law := by
  by_cases hz : t = 0
  · subst t
    rcases initial hs with h|h
    · simp [h]
    · haveI := prob
      simp [h,quote]
  · simp [quote,hz]
theorem hidden : ¬ @Measurable _ _ (history d 1) _ size := by
  intro hm
  have z := equalSignals (hm (measurableSet_singleton (0:ℝ))) 0 1 (by
    intro t h
    by_cases hz : t = 0 <;> simp [quote,signal,hz])
  norm_num [size,signal,spike,Set.indicator] at z
theorem conditional (t : ℝ) (s : Set ℕ)
    (hs : @MeasurableSet _ (history d t) s) :
    (∫ w in s, signal w ∂law) = ∫ w in s, size w ∂law := by
  have agree := equalSignals hs 0 1 (by
    intro r _
    by_cases hz : r = 0 <;> simp [quote,signal,hz])
  have e : law (s ∩ {1}) = law (s ∩ {0}) := by
    by_cases h : 0 ∈ s
    · have h1 := agree.mp h
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h1),
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h),atomic.1,atomic.2]
    · rw [Set.inter_singleton_eq_empty.mpr (mt agree.mpr h),
          Set.inter_singleton_eq_empty.mpr h]
  unfold size
  have sum : Integrable (fun w => signal w + spike 1 w) (law.restrict s) :=
    (finite.add (spikeInt 1)).integrableOn
  rw [integral_sub sum (spikeInt 0).integrableOn,
    integral_add finite.integrableOn (spikeInt 1).integrableOn]
  unfold spike
  rw [setIntegral_indicator (ms _),setIntegral_indicator (ms _),setIntegral_const,
      setIntegral_const,e]
  ring
theorem point (n : ℕ) : signal (n+1) = 1 ↔ n = 0 := by
  simp only [signal,Nat.add_sub_cancel]
  constructor
  · intro h
    by_contra hn
    exact (one_lt_pow (by norm_num : (1:ℝ)<2) hn).ne h.symm
  · intro h; simp [h]
theorem dependent : ¬(∀ a : Set par.Outcome, @MeasurableSet _ (history d d.finish) a →
     ∀ b : Set ℝ, MeasurableSet b →
     d.law (a ∩ d.size ⁻¹' b) = d.law a * d.law (d.size ⁻¹' b)) := by
  intro h
  let a := signal ⁻¹' {(1:ℝ)}
  have ha : @MeasurableSet _ (history d d.finish) a := by
    have h := visible 1 zero_le_one
    rw [show quote 1 = signal by simp [quote]] at h
    exact h (measurableSet_singleton _)
  have bad := h a ha {0} (measurableSet_singleton _)
  have pre : size ⁻¹' {(0:ℝ)} = {0} := by
    ext n
    by_cases h : n = 0
    · simp [h,size,signal,spike,Set.indicator]
    · have hp : 0 < signal n := by unfold signal; positivity
      have hn : 0 ≤ spike 1 n := by simp [spike,Set.indicator]; split <;> norm_num
      have hz : spike 0 n = 0 := by simp [spike,Set.indicator,h]
      simp only [Set.mem_preimage,Set.mem_singleton_iff,size,hz]
      exact iff_of_false (by linarith) h
  have h0 : (0:ℕ) ∈ a := by simp [a,signal]
  have b1 : base a = ENNReal.ofReal (3/4) := by
    rw [lawOn,tsum_eq_single 0]
    · simp [a,signal,mass]
    · intro n hn
      simp [a,point,hn]
  have ma : law a = ENNReal.ofReal (6/7) := by
    simp [law,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,Set.indicator,h0,b1,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4/7)]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  change law (a ∩ size ⁻¹' {(0:ℝ)}) = law a * law (size ⁻¹' {(0:ℝ)}) at bad
  rw [pre,Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h0),atomic.1,ma] at bad
  have := congrArg ENNReal.toReal bad
  norm_num [ENNReal.toReal_mul] at this

theorem admitted : (model par).accepts d := by
  haveI := prob
  refine ⟨prob,one_pos,zero_le_one,le_rfl,by norm_num [d],?_,fun s _ => ms _,sizeInt,
    hidden,?_,?_,dependent⟩
  · intro w
    change 0 ≤ size w
    by_cases h : w = 0
    · simp [h,size,signal,spike,Set.indicator]
    · have hn : 0 ≤ spike 1 w := by simp [spike,Set.indicator]; split <;> norm_num
      have hz : spike 0 w = 0 := by simp [spike,Set.indicator,h]
      simp only [size,hz,sub_zero]
      exact add_nonneg (sigNN _) hn
  · intro t ht _
    have q : Integrable (quote t) law := by
      unfold quote
      split
      · exact integrable_const _
      · exact finite
    refine ⟨visible t ht,q,?_,?_,fun s _ => ms _,q⟩
    · intro w
      change 0 ≤ quote t w
      unfold quote
      split
      · exact integral_nonneg sigNN
      · exact sigNN _
    · intro a ha
      exact (later t _ ha).trans (conditional t _ ha)
  · intro s t h1 h2 _ 
    refine ⟨le_rfl,?_⟩
    intro a ha
    have le : history d s ≤ history d t := by
      apply iSup_le
      intro i
      exact le_iSup (fun j : {u : ℝ // 0 ≤ u ∧ u ≤ t} =>
        MeasurableSpace.comap (d.market j.val) inferInstance) ⟨i.val,i.property.1,i.property.2.trans h2⟩
    exact (later t a (le _ ha)).trans (later s a ha).symm

theorem offered : (submitted par).feasible d posted := by
  apply (Contract.raw d posted).mpr
  refine ⟨⟨le_rfl,?_,(Contract.menu d posted).mpr ?_⟩,?_⟩
  · have e : {w | posted.price w < 0} = ∅ := by
      ext w
      simpa [posted] using (div_nonneg (sigNN w) (by norm_num : (0:ℝ) ≤ 2))
    rw [e,measure_empty]
  · have h := visible 1 zero_le_one
    rw [show quote 1 = signal by simp [quote]] at h
    letI := history d 1
    exact h.div_const _
  · intro a ha
    have hm := (Contract.gen d 0 a).mp ha
    apply (Contract.budget d admitted posted a hm).mpr
    rcases initial hm with e|e
    · simp [e]
    · rw [e,Measure.restrict_univ]
      change (∫ w, payment d posted w ∂law) ≤ ∫ _w, (0:ℝ) ∂law
      rw [integral_undef infinite]
      simp

theorem separated :
    (model par).accepts d ∧
    ∃ x, (submitted par).feasible d x ∧ ∀ y, (model par).feasible d y →
      ¬ (payment d ((model par).observe d y) =ᵐ[d.law]
          payment d ((submitted par).observe d x)) := by
  refine ⟨admitted,posted,offered,?_⟩
  intro y h e
  exact infinite (h.2.2.2.1.congr e)
theorem mismatch : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro h
  obtain ⟨a,x,b,c⟩ := separated
  obtain ⟨y,hy,e,_⟩ := ((h par).2 d a _ _).mpr ⟨x,b,rfl,rfl⟩
  exact c y hy (by rw [e])
end Scope31
end
#print axioms Scope31.separated
#print axioms Scope31.mismatch
"""


def _bridge(pid):
    if pid == "P0455":
        return _PAYMENT, ("Scope31.separated", "Scope31.mismatch")
    if pid == "P0505":
        return _QUEUE, ("Scope31.separated", "Scope31.mismatch")
    if pid in _OBSERVABLE:
        return _observation(pid)
    a, b, direction = ("submitted", "model", "mpr") if pid in _CANDIDATE else (
        "model", "submitted", "mp")
    names = "Scope31.separated", "Scope31.mismatch", (
        {"P0013": "commonStorage", "P0490": "emptyStart", "P0529": "fullClaim"}.get(pid, "effective"))
    op = "open Boundary" if _module(pid) == "Boundary" else (
        "open DiscountWitness" if pid == "P0526" else "")
    senses, pattern, conclusion = "", "⟨x,hx⟩", "exact none ⟨y,hy⟩"

    def attainable(obj, var):
        pred = f"({obj} p).feasible d {var}"
        if pid in _CUTOFF:
            sense, cut = _CUTOFF[pid]
            sign = "≤" if sense == "min" else "≥"
            typ = "ENNReal" if pid == "P0490" else "ℝ"
            pred += f" ∧ ({obj} p).value d {var} {sign} ({cut} : {typ})"
        return f"∃ {var}, {pred}"

    if pid in _CUTOFF:
        sense = _CUTOFF[pid][0]
        senses = f"(model p).sense = .{sense} ∧ (submitted p).sense = .{sense} ∧"
        pattern = "_,_,⟨x,hx,cut⟩"
        conclusion = "refine none ⟨y,hy,?_⟩\n  rw [hv]\n  exact cut"
    code = f"""import {_module(pid)}
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option autoImplicit false
set_option linter.unusedVariables false
{_EXTRA.get(pid, "")}
open WholeReference
{op}
namespace Scope31
noncomputable section
theorem separated :
    ∃ (p : WholeReference.Parameter) (d : WholeReference.Input p),
      (model p).accepts d ∧ {senses}
      ({attainable(a,'x')}) ∧ ¬ ({attainable(b,'y')}) := by
{_proof(pid)}

theorem mismatch :
    ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro hall
  obtain ⟨p,d,ha,{pattern},none⟩ := separated
  obtain ⟨y,hy,_,hv⟩ := ((hall p).2 d ha _ _).{direction} ⟨x,hx,rfl,rfl⟩
  {conclusion}
end
end Scope31
"""
    return code + "".join(f"#print axioms {name}\n" for name in names), names


def _chain(pid):
    module = _module(pid)
    if pid == "P0505":
        chain = {}
    elif pid in _OBSERVABLE:
        source = (Path(__file__).resolve().parent / _OBSERVABLE[pid][0]).read_bytes()
        chain = {"Proof": source}
    else:
        sources = templates.index()[pid][0]["modules"]
        chain = {name: templates.source(sources[name]) for name in dict.fromkeys(("Proof", module))}
    return chain


def _check(pid, work, compiler, root):
    from . import scoped39
    chain = _chain(pid)
    sources = {name: templates.digest(src) for name, src in chain.items()}
    if not isinstance(compiler, basis.rows.LeanWithImports):
        compiler = basis.with_mathlib(compiler)
    for p in work.glob("*.olean"):
        if p.stem in {"Proof", "Upgrade", "Boundary"}:
            continue
        try:
            os.link(p, root / p.name)
        except OSError:
            shutil.copyfile(p, root / p.name)
    for name in chain:
        proof_limits.mark_phase("reference-separation-" + name)
        path = root / (name + ".lean")
        path.write_bytes(chain[name])
        with proof_limits.attempt_window(160):
            log = basis.rows.run_lean(
                compiler, root, ["-Dlinter.unusedVariables=false", "-o", name + ".olean", path.name]
            )
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                return None
    code, names = _bridge(pid)
    proof_limits.mark_phase("reference-separation")
    supplement = scoped39.attempt(pid, compiler, root, work)
    if supplement:
        code, out, proof = supplement
    else:
        with proof_limits.attempt_window(160):
            out = basis.rows.run_lean(compiler, root, ["--stdin"], code)
            basis.rows.audit(out, names)
    if proof_limits.expired():
        return None
    status = "separated-cost" if pid in _CUTOFF else "separated-feasibility"
    evidence = dict(
        route="reference-separation",
        scope="reference-only",
        source_sha256=templates.digest(code.encode()),
        compiled_submission_sha256=templates.digest((work / "Submission.lean").read_bytes()),
        reference_sha256=templates.digest((work / "WholeReference.lean").read_bytes()),
        module_sha256={name: sources[name] for name in chain},
        log_sha256=templates.digest(out.encode()),
    )
    witness = dict(
        trigger=_TRIGGERS[pid],
        attainable_by="submission" if pid in _CANDIDATE else "reference",
        limitation="This witness is admitted by the reference interface. It need not satisfy the paper interpretation.",
    )
    if pid in _CUTOFF:
        witness["sense"], witness["threshold"] = _CUTOFF[pid]
    if pid == "P0505":
        witness["limitation"] = (
            "Zero cost is attained by the submission only. This does not assert a positive "
            "gap between infima or address a completed filtration."
        )
    if pid in _OBSERVABLE:
        status = "separated-observable"
        witness["metric"] = _OBSERVABLE[pid][1]
        witness["limitation"] = "The two models differ on a reported economic observable. No gap between optimal values is asserted."
    if pid == "P0455":
        witness["limitation"] = (
            "The difference survives almost-sure equality of payments under the public "
            "first-moment assumption. A finite second moment would exclude this input."
        )
    result = dict(
        problem=pid,
        stage="lean",
        whole="different",
        scope="reference-only",
        business_status=status,
        certificate="refutation-of-whole-equivalence",
        proof_route=evidence["route"],
        strict_check=dict(evidence, status="different", theorems=[names[1]]),
        effective_check={"fixed": dict(evidence, status=status, theorems=[names[0]], witness=witness)},
    )
    if supplement:
        fixed = result["effective_check"]["fixed"]
        fixed["semantic39"] = proof
        if "mathematical_model_sha256" in proof:
            fixed["mathematical_model_sha256"] = proof["mathematical_model_sha256"]
    if len(names) > 2:
        result["interpretation_proof"] = dict(
            scope="see-theorem-hypotheses",
            module="Proof",
            source_sha256=sources["Proof"],
            theorem=names[2],
            audited=True,
        )
    return result


def check_ready(pid, work, compiler, interface):
    """Try a checked stronger separation, falling through on any failed proof."""
    if pid not in _TRIGGERS or proof_limits.expired():
        return None
    module, *_, rules = interface
    if module != "WholeReference" or rules != {"fixed": "WholeReference.model p"}:
        return None
    try:
        with tempfile.TemporaryDirectory(prefix="ortopia-scope-") as tmp:
            return _check(pid, work, compiler, Path(tmp))
    except (KeyError, ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
        return None
