"""Index separation on typed public models, using freshly compiled Lean definitions."""

from __future__ import annotations
from hashlib import sha256
import subprocess

import proof_limits
from whole import basis
from whole.effective_search import GOLD

_BASE = (
    """import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import PlanGraph
import Submission

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
"""
    + GOLD
    + """WholeReference.model p

namespace IndexGap
open ModelJudge
variable {I P V : Type} {a b : Model I P V}

theorem costGap (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (apart : ∀ y : b.Raw d, b.feasible d y → b.value d y ≠ a.value d x) :
    ¬ PlanGraph.Equivalent a b := by
  apply PlanGraph.refOnly d x hd hx
  rintro ⟨y,hy,_,hv⟩
  exact apart y hy hv

theorem publicGap (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (apart : ∀ y : b.Raw d, b.feasible d y → b.observe d y = a.observe d x →
       b.value d y ≠ a.value d x) :
    ¬ PlanGraph.Equivalent a b := by
  apply PlanGraph.refOnly d x hd hx
  rintro ⟨y,hy,ho,hv⟩
  exact apart y hy ho hv
end IndexGap

"""
)

_CASES = {
    "P0270": """
open WholeReference
abbrev p : GParam := ⟨2,1,0,1⟩
def v (b : Bus p) : ℝ := if b.val = 0 then 1 else 2
def d : GInput p where
  state := fun _ => .idle
  position := fun _ => 0
  history := fun _ _ => 0
  remaining := fun _ => 0
  distance := fun _ => 2
  slow := v
  fast := v
  capacity := fun _ => 1
  cost := fun _ => 1
  origin := fun _ => 0
  destination := fun _ => 1
  size := fun _ => 1
  onboard := fun _ => none
  historicalPickup := fun _ => 0
  requested := fun _ => 0
  now := 0
  boardTime := 0
  exitTime := 0
  turnaround := 0
  maxDwell := 1
  window := 2
  bigM := 100
  waitWeight := 1
  rideWeight := 1
  tripWeight := 1

def atStop (b : Bus p) (_ : Trip p) (s : Stop p) : ℝ :=
  if s.val = 0 then 0 else if b.val = 0 then 2 else 1
def x : GPlan p where
  active := fun b _ => decide (b.val = 1)
  assign := fun _ => (1,0)
  arrive := atStop
  depart := atStop
  load := fun b _ i => if b.val = 1 ∧ i.val = 0 then 1 else 0
  dwell := fun _ _ _ => 0
  pickup := fun _ => 0
  dropoff := fun _ => 1
  waitBound := 0

theorem indexAdmitted : (gold p).accepts d := by
  simp only [gold, WholeReference.model, d, v, Bus, Stop, WholeReference.Group, p, Fin.forall_fin_succ,
    Fin.val_succ, Fin.lt_def]
  <;> norm_num
theorem indexFeasible : (gold p).feasible d x := by
  simp only [gold, WholeReference.model, feasible, initial, station, firstStop, board, exits, bit]
  simp only [atStop, d, v, x, Bus, Stop, Trip, WholeReference.Group, p, Fin.sum_univ_one,
    Fin.sum_univ_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.val_succ, Fin.le_def,
    Fin.lt_def, Fin.ext_iff, Fin.val_last]
  <;> norm_num [atStop, Fin.ext_iff, abs_eq_max_neg, max_def]

theorem noMatchingPlan (y : (submitted p).Raw d) (hf : (submitted p).feasible d y)
    (same : (submitted p).observe d y = (gold p).observe d x) : False := by
  change y = x at same
  subst y
  have h := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 0 1
  simp only [d, x, atStop, v, p, Fin.sum_univ_two] at h
  norm_num at h
theorem indexSeparation : ¬ PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x indexAdmitted indexFeasible
  rintro ⟨y,hy,ho,_⟩
  exact noMatchingPlan y hy ho
#print axioms noMatchingPlan
""",
    "P0123": """
open WholeReference
abbrev p : GParam := ⟨2,1,10,1,fun _ => 0,0⟩
def saving (i : Train p) (_ : Station p) : ℝ := if i.val = 0 then 1 else 2
def d : GInput p where
  probability := fun _ => 1
  origin := fun _ _ => 0
  destination := fun _ _ => 2
  arrives := fun _ _ => 1
  riders := fun _ _ => 1
  baseline := fun i => if i.val = 0 then 1 else 6
  adjustmentLow := fun _ => 0
  adjustmentHigh := fun _ => 0
  dwellLow := fun _ _ => 0
  dwellHigh := fun _ _ => 1
  travel := fun _ _ => 3
  acceleration := saving
  deceleration := saving
  headway := 1
  directArc := fun _ _ _ => false
  directTime := fun _ _ _ => 1
  capacity := 1
  inventory := fun _ => 1
  inventoryLimit := fun _ => 2
  scheduledCost := fun _ _ => 1
  directCost := fun _ _ _ => 1
  passengerWeight := 1
  operatingWeight := 1
  timeValue := 1
  waitingWeight := 1
  ridingWeight := 1
def whenAt (i : Train p) (u : Station p) : Minute p :=
  if i.val = 0 then (if u.val = 0 then ⟨0,by decide⟩ else if u.val = 1 then ⟨2,by decide⟩ else ⟨4,by decide⟩)
  else (if u.val = 0 then ⟨5,by decide⟩ else if u.val = 1 then ⟨6,by decide⟩ else ⟨7,by decide⟩)
def x : GPlan p where
  shared := ⟨fun _ u => decide (u.val ≠ 1),whenAt,whenAt⟩
  response := fun _ => ⟨fun _ _ => 0,fun _ _ _ => none,fun _ => .inl 0⟩

theorem indexAdmitted : (gold p).accepts d := by
  simp only [gold, WholeReference.model, d, Scenario, WholeReference.Group, p, Fin.sum_univ_one]
  <;> norm_num
theorem noChange (w : Scenario p) (u v : Station p) (t : Minute p) :
    stock d x w u v t = 1 := by
  simp [stock, x, d, directModules, modules]
theorem indexFeasible : (gold p).feasible d x := by
  constructor
  · simp only [timetableOk, d, x, clock, saving, bit, Train, Station, p,
      Fin.forall_fin_succ, Fin.val_succ, Fin.val_last]
    <;> norm_num [whenAt, Fin.val_succ]
  · intro w
    simp only [responseOk, noChange]
    simp [d, x, WholeReference.Group, p, directModules]

theorem noMatchingPlan (y : (submitted p).Raw d) (hf : (submitted p).feasible d y)
    (same : (submitted p).observe d y = (gold p).observe d x) : False := by
  change y.1 = x at same
  have h := (hf.2.2.2.1 0 1 2 (by decide)).2
  simp only [same, d, x, saving, whenAt, p, Fin.sum_univ_two] at h
  norm_num at h
theorem indexSeparation : ¬ PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x indexAdmitted indexFeasible
  rintro ⟨y,hy,ho,_⟩
  exact noMatchingPlan y hy ho
#print axioms noMatchingPlan
""",
    "P0475": """
open WholeReference
abbrev p : GParam := ⟨1,1,2⟩
def c (g : Product p) : ℝ := if g.val = 1 then 2 else 0
def d : GInput p where
  cost := fun _ g => c g
  intercept := fun _ g => 4 + c g
  sensitivity := fun _ g _ h => if h = g then 1 else 0
  sigma := 0
  risk := fun _ => 0
def x : GPlan p where
  production := fun _ _ => 1
  orders := fun _ _ => 1
  wholesale := fun g => 2 + c g

theorem diagonal (z : Retail p) (g : Product p) :
    matrix d z 0 g = 2 * z 0 g := by
  simp [matrix, d, p, Fin.sum_univ_one, mul_ite, ite_mul]

theorem indexAdmitted : (gold p).accepts d := by
  refine ⟨by decide, by decide, by decide, le_rfl, fun _ => ⟨le_rfl, by norm_num [d]⟩, ?_⟩
  rintro z ⟨j,g,h⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [Fin.sum_univ_one]
  simp only [diagonal]
  apply Finset.sum_pos'
  · intro i _
    nlinarith [sq_nonneg (z 0 i)]
  · exact ⟨g, Finset.mem_univ _, by nlinarith [sq_pos_of_ne_zero h]⟩

theorem indexFeasible : (gold p).feasible d x := by
  constructor
  · refine ⟨fun _ _ => by norm_num [x], fun g => ?_, ?_⟩
    · simp only [x, Fin.sum_univ_one]
    · intro j g
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [diagonal]
      norm_num [d, x] <;> linarith
  · intro i y h _
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Finset.sum_le_sum
    intro g _
    have hb := h.2.1 g
    rw [Fin.sum_univ_one, Fin.sum_univ_one] at hb
    have hq := (h.2.2 0 g).2.2
    rw [diagonal] at hq
    simp only [d, zero_mul, sub_zero, div_one] at hq
    change (y.wholesale g - c g) * y.production 0 g ≤ (2 + c g - c g) * 1
    rw [hb]
    nlinarith [sq_nonneg (y.orders 0 g - 1)]

theorem differentCost (y : (submitted p).Raw d) (_ : (submitted p).feasible d y)
    (same : (submitted p).observe d y = (gold p).observe d x) :
    (submitted p).value d y ≠ (gold p).value d x := by
  change y = x at same
  subst y
  intro he
  have hu := congrFun he (0 : Maker p)
  simp only [submitted, gold, WholeReference.model, profit] at hu
  simp only [d, x, p, Fin.sum_univ_two, c] at hu
  norm_num at hu
theorem indexSeparation : ¬ PlanGraph.Equivalent (gold p) (submitted p) :=
  IndexGap.publicGap d x indexAdmitted indexFeasible differentCost
#print axioms differentCost
""",
    "P0502": """
def p : GParam := ⟨2,1,Unit⟩
def d : GInput p where
  period := 2
  routeLength := 4
  speed := 1
  alightTime := 0
  operationRate := 0
  timeLeft := fun _ => 1
  sparePosition := fun _ => 0
  scheduled := fun _ => 0
  reached := fun _ _ => 0
  occupancy := fun _ i => if i.val = 1 then 1 else 0
  passengerIntegral := fun _ _ => 0
  retirementIntegral := fun _ _ _ => 0
  deadhead := fun a b => min |a-b| (4-|a-b|)
  expectation := fun f => f ()
  continuation := fun _ load _ _ => load ⟨1,by decide⟩
def x : GPlan p := ⟨fun _ _ => 0, fun _ => 0⟩

theorem indexAdmitted : (gold p).accepts d := by
  norm_num [gold, WholeReference.model, d, p]
theorem indexFeasible : (gold p).feasible d x := by
  simp only [gold, WholeReference.model]
  norm_num [d, x, p, Fin.sum_univ_one, Fin.sum_univ_two]
theorem differentCost (y : (submitted p).Raw d) (_ : (submitted p).feasible d y) :
    (submitted p).value d y ≠ (gold p).value d x := by
  simp only [gold, WholeReference.model, submitted]
  norm_num [d, x, p, Fin.sum_univ_two, Fin.sum_univ_one]
theorem indexSeparation : ¬ PlanGraph.Equivalent (gold p) (submitted p) :=
  IndexGap.costGap d x indexAdmitted indexFeasible differentCost
theorem indexObjectiveGap :
    (gold p).sense = .min ∧ (submitted p).sense = .min ∧
    (gold p).accepts d ∧ (gold p).feasible d x ∧
    ∃ z, (submitted p).feasible d z ∧
      ∀ y, (gold p).feasible d y → (submitted p).value d z < (gold p).value d y := by
  refine ⟨rfl, rfl, indexAdmitted, indexFeasible, x, ?_, ?_⟩
  · simp only [submitted]
    norm_num [d, x, p, Fin.sum_univ_one, Fin.sum_univ_two]
  · intro y _
    simp only [gold, WholeReference.model, submitted]
    norm_num [d, x, p, Fin.sum_univ_two, Fin.sum_univ_one]
#print axioms indexObjectiveGap
#print axioms differentCost
""",
    "P0215": """
open WholeReference
def p : GParam := ⟨1,1,1,1,2,fun _ => 1,fun _ _ => 1⟩
def d : GInput p where
  earliest := fun _ => ⟨0,by decide⟩
  latest := fun u => u
  qualityWeight := 1
  scheduleWeight := 1
  conversion := 1
  scheduleValue := fun _ _ => 0
  capacity := fun _ _ => 2
  upper := fun _ _ _ _ t => if t.val = 1 then 3 else 1
  lower := fun _ _ _ _ _ => 0
  penalty := fun _ => 1
  production := fun _ _ _ t => if t.val = 1 then 1 else 0
  composition := fun _ _ _ _ _ => 2
def x : GPlan p where
  select := fun _ _ => true
  route := fun _ _ _ _ _ t u => if t.val = 1 ∧ u.val = 1 then 1 else 0

theorem indexAdmitted : (gold p).accepts d := by
  norm_num [gold, WholeReference.model, legal, d, p, Fin.le_def]
theorem indexFeasible : (gold p).feasible d x := by
  simp only [gold, WholeReference.model, WholeReference.feasible, arrivals]
  simp only [bit, d, x, p,
    Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_succ, Fin.val_succ, Fin.le_def]
  <;> norm_num
theorem differentCost (y : (submitted p).Raw d) (_ : (submitted p).feasible d y)
    (same : (submitted p).observe d y = (gold p).observe d x) :
    (submitted p).value d y ≠ (gold p).value d x := by
  change y = x at same
  subst y
  simp only [gold, WholeReference.model, submitted, objective, penaltyCost, arrivals]
  simp only [d, x, p,
    bit, Fin.sum_univ_one, Fin.sum_univ_two, Fin.val_succ, Fin.le_def]
  <;> norm_num [max_def]
theorem indexSeparation : ¬ PlanGraph.Equivalent (gold p) (submitted p) :=
  IndexGap.publicGap d x indexAdmitted indexFeasible differentCost
#print axioms differentCost
""",
}


def source(pid):
    imports = (
        "import Mathlib.Algebra.Order.BigOperators.Group.Finset\n"
        "import Mathlib.Tactic.Linarith\n"
        if pid == "P0475"
        else ""
    )
    return (
        imports
        + _BASE
        + _CASES[pid]
        + """
#print axioms indexAdmitted
#print axioms indexFeasible
#print axioms indexSeparation
end
"""
    )


# Select a trusted input shape by problem. A shape alone says nothing about
# equivalence; both the legal instance and the separation must elaborate.
_DETAILS = {
    "P0270": (
        "counterexample-needs-review",
        "两辆车在同一距离上的合法行驶时间分别为 2、1。提交无法实现参考方案的完整车辆时刻。结论只针对公开坐标，不排除其他解码。",
    ),
    "P0123": (
        "counterexample-needs-review",
        "两列车跳站节约各为 1、2，参考方案跳过中间站。提交无法用任何私有变量实现该公开方案。结论仅覆盖允许列车节约不同的一般公式，不代表给定的零节约实例。",
    ),
    "P0475": (
        "counterexample-needs-review",
        "两个产品的单位成本分别为 0、2，需求截距分别为 4、6。"
        "参考方案已核查所有单边偏离。提交在同一公开均衡方案下无法保留制造商利润，"
        "结论不排除另有解码。",
    ),
    "P0502": (
        "separated-cost",
        "两班车到达位置相同，载客量不同，续值读取第二班载客量。"
        "同一合法输入下，提交存在一个可行方案，成本严格低于参考模型的所有可行方案。"
        "结论限于公开的一步 Bellman 模型。",
    ),
    "P0215": (
        "counterexample-needs-review",
        "两期质量上限分别为 1、3，只在第二期发运品位为 2 的货物。"
        "同一公开选产及发运方案不能同时保留参考费用。"
        "结论只针对现有公开坐标，未排除其他解码。",
    ),
}


def check_ready(pid, work, compiler):
    """Attempt a complete typed separation theorem, never a syntactic test."""
    if pid not in _CASES or proof_limits.expired():
        return None
    text = source(pid)
    names = [
        "indexAdmitted",
        "indexFeasible",
        "noMatchingPlan" if pid in {"P0123", "P0270"} else "differentCost",
        "indexSeparation",
    ]
    if pid == "P0502":
        names.append("indexObjectiveGap")
    proof_limits.mark_phase("index-separation")
    try:
        with proof_limits.attempt_window(180):
            log = basis.rows.run_lean(compiler, work, ["--stdin"], text)
        basis.rows.audit(log, names)
    except (ValueError, subprocess.TimeoutExpired):
        return None
    if proof_limits.expired():
        return None
    status, detail = _DETAILS[pid]
    proof = dict(
        status=status,
        criterion="¬ PlanGraph.Equivalent (gold p) (submitted p)",
        theorems=names,
        detail=detail,
        proof="unified/indices.py",
        source_sha256=sha256(text.encode()).hexdigest(),
        compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
    )
    return dict(
        problem=pid,
        stage="lean",
        whole="different",
        strict_result="not-passed",
        criterion="lean-plan-1",
        scope="reference-only",
        certificate="refutation-of-whole-equivalence",
        business_status=status,
        effective_check={"fixed": proof},
    )
