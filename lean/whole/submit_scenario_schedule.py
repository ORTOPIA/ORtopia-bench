"""P0079 scenario scheduling on the actual finite set of signed clock times."""
from copy import deepcopy

AXES = {
    "machine": (["生产机器"], "p.machines"),
    "job": (["待排程作业"], "p.jobs"),
    "scenario": (["加工时间情景"], "p.scenarios"),
    "moment": (["给定可选开始时刻"], "d.times.card"),
}

FIELDS = {
    "clock": ("所列时刻的实际整数时间", "moment", "input", "number",
              "fun t => (ScheduleClock.atTime d.times t : ℝ)"),
    "duration": ("机器在该情景下的作业加工时长", "machine job scenario", "input", "number", "d.processing"),
    "release": ("作业释放时刻", "job", "input", "number", "d.release"),
    "requirement": ("机器加工作业所需资源量", "machine job", "input", "number", "d.demand"),
    "capacity": ("机器资源容量", "machine", "input", "number", "d.capacity"),
    "weight": ("情景权重", "scenario", "input", "number", "d.weight"),
    "assignment": ("情景揭晓前的机器指派记录", "machine job", "decision", "bool", "x.plan.assigned"),
    "start": ("各情景的作业开始记录", "machine job moment scenario", "decision", "bool",
              "fun i j t w => x.plan.starts i j (ScheduleClock.atTime d.times t) w"),
    "evaluation": ("情景完工评价时刻", "scenario", "decision", "number", "x.finish"),
    "machineEvaluation": ("机器层面情景评价时刻", "machine scenario", "decision", "number", "x.machineFinish"),
}
INDEX = {"i":"machine", "j":"job", "t":"moment", "u":"moment", "w":"scenario"}


def bind(operator, indices, expression):
    for i in reversed(indices):
        expression = [operator, i, INDEX[i], expression]
    return expression


def at(key, *indices):
    return ["at", key, *indices]


def formulas():
    def record(key, *indices):
        return ["eq", at(key, *indices), ["bool", True]]
    def indicator(prop, term=1):
        return ["ifProp", prop, term, 0]
    def row(key, meaning, indices, expr, kind="constraint"):
        return key, (kind,[meaning],bind("all",indices,expr))
    assigned = record("assignment","i","j")
    start = record("start","i","j","t","w")
    dur = at("duration","i","j","w")
    t, u = at("clock","t"), at("clock","u")
    finish = at("evaluation","w")
    active = ["and",record("start","i","j","u","w"),["le",u,t],["lt",t,["add",u,dur]]]
    return dict([
        row("dur","每种加工时间严格为正","ijw",["lt",0,dur],"input"),
        row("assign","每项作业必须指派给一台机器","j",["eq",bind("sum","i",indicator(assigned)),1]),
        row("machineBound","机器层面评价不得超过情景评价","iw",["le",at("machineEvaluation","i","w"),finish]),
        row("completed","情景评价覆盖每一选中作业的完成时刻","ijw",
            ["le",bind("sum","t",indicator(start,["add",t,dur])),finish]),
        row("consistent","只能在事前指派的机器上开始","ijtw",["implies",start,assigned]),
        row("once","每项作业在每个情景恰好开始一次","jw",["eq",bind("sum","it",indicator(start)),1]),
        row("resource","加工开始时占用资源且完成时释放","itw",
            ["le",bind("sum","ju",indicator(active,at("requirement","i","j"))),at("capacity","i")]),
        row("early","早于释放时刻的开始记录归零","ijt",["implies",["lt",t,at("release","j")],
            bind("all","w",["eq",at("start","i","j","t","w"),["bool",False]])]),
        row("nonnegativeFinish","情景完工评价非负","w",["le",0,finish]),
        row("nonnegativeMachine","机器层面评价非负","iw",["le",0,at("machineEvaluation","i","w")]),
        ("objective",("objective",["最小化情景完工评价的加权总和"],
            bind("sum","w",["mul",at("weight","w"),finish]))),
    ])


CLOCK_LEMMAS = """
namespace ScheduleClock
def atTime (s : Finset ℤ) (i : Fin s.card) : ℤ := s.orderEmbOfFin rfl i

theorem sumTime {α : Type} [AddCommMonoid α] (s : Finset ℤ) (f : ℤ → α) :
    (∑ i : Fin s.card, f (atTime s i)) = ∑ t ∈ s, f t := by
  classical
  calc
    _ = ∑ t : ↥s, f t := (s.orderIsoOfFin rfl).toEquiv.sum_comp (fun t : ↥s => f t)
    _ = _ := Finset.sum_coe_sort s f

theorem allTime (s : Finset ℤ) (f : ℤ → Prop) :
    (∀ i : Fin s.card, f (atTime s i)) ↔ ∀ t ∈ s, f t := by
  constructor
  · intro h t ht
    obtain ⟨i,hi⟩ := (s.orderIsoOfFin rfl).surjective ⟨t,ht⟩
    have e : atTime s i = t := congrArg Subtype.val hi
    exact e ▸ h i
  · intro h i
    exact h _ (s.orderEmbOfFin_mem rfl i)

theorem count {n} (f : Fin n → ℕ) :
    ((∑ i, f i)=1) ↔ ((∑ i, (f i : ℝ))=1) := by
  exact_mod_cast Iff.rfl
end ScheduleClock
"""


def schedule_profile(profile):
    symbols = {k: ([meaning], axes.split(),kind,sort,expr)
               for k,(meaning,axes,kind,sort,expr) in FIELDS.items()}
    # A zero processing time separates the two input domains if strictness is lost.
    # An empty job set also admits a positive evaluation, so dropping its cost is observable.
    singleton = ("(⟨1,1,1⟩ : Parameter)", "⟨{0},fun _ _ _ => 0,fun _ => 0,fun _ _ => 1,fun _ => 1,fun _ => 1⟩",
                 "⟨⟨fun _ _ => true,fun _ _ _ _ => true⟩,fun _ => 1,fun _ _ => 0⟩")
    empty = ("(⟨0,0,1⟩ : Parameter)", "⟨∅,fun _ _ _ => 1,fun _ => 0,fun _ _ => 1,fun _ => 1,fun _ => 1⟩",
             "⟨⟨fun _ _ => false,fun _ _ _ _ => false⟩,fun _ => 1,fun _ _ => 0⟩")
    proof = (
        "  unfold gradingModel WholeReference.model WholeReference.feasible\n"
        "  simp only [gold1,gold2,gold3,gold4,gold5,gold6,gold7,gold8,gold9,"
        "← ScheduleClock.sumTime,← ScheduleClock.allTime, Int.cast_le, ← Nat.cast_inj (R := ℝ),"
        "Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]"
    )
    return profile(AXES,symbols,formulas(),("WholeReference.model","WholeReference.feasible"),(empty,singleton),
                   imports=("Mathlib.Data.Finset.Sort",),supporting_lemmas=CLOCK_LEMMAS,
                   cover_proofs={"constraint":proof}, compare_observation="skip")


def schedule_sample():
    return dict(version="formula-meaning-1",sense="min",axes={k:meta[0][0] for k,meta in AXES.items()},
                symbols=[dict(id=k,meaning=m,axes=a.split(),kind=g,sort=t) for k,(m,a,g,t,_) in FIELDS.items()],
                formulas=[dict(id=f"rule{i}",kind=g,meaning=m[0],expr=deepcopy(term))
                          for i,(g,m,term) in enumerate(formulas().values())])
