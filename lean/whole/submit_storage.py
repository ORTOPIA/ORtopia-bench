"""P0062 archived MILP M1–M11, with a distinct optional terminal input."""
from pathlib import Path

AXES = {"period": (["运行时段"],"p"), "time": (["储能状态时点"],"p+1")}
FIELDS = {
    "revenue": ("发电单位收益",["period"],"number"), "fee": ("充电单位费用",["period"],"number"),
    "minP": ("充电功率下限",[],"number"), "maxP": ("充电功率上限",[],"number"),
    "minG": ("发电功率下限",[],"number"), "maxG": ("发电功率上限",[],"number"),
    "low": ("储能状态下界",[],"number"), "high": ("储能状态上界",[],"number"),
    "chargeFactor": ("充电能量转换系数",[],"number"), "generationFactor": ("发电能量转换系数",[],"number"),
    "target": ("可选期末储能目标",[],"optional-number"), "charge": ("充电功率",["period"],"number"),
    "generate": ("发电功率",["period"],"number"), "energy": ("储能状态",["time"],"number"),
    "chargeMode": ("充电模式",["period"],"bool"), "generationMode": ("发电模式",["period"],"bool"),
}
DECISIONS = {"charge","generate","energy","chargeMode","generationMode"}


def storage_profile(profile):
    fields={k:([label],order,"decision" if k in DECISIONS else "input",sort,
               ("x." if k in DECISIONS else "d.")+k) for k,(label,order,sort) in FIELDS.items()}
    rows={}
    for tag,label,term in [
        ("M2","充电模式功率区间","∀ t, d.minP * Audit.bit (x.chargeMode t) ≤ x.charge t ∧ x.charge t ≤ d.maxP * Audit.bit (x.chargeMode t)"),
        ("M3","发电模式功率区间","∀ t, d.minG * Audit.bit (x.generationMode t) ≤ x.generate t ∧ x.generate t ≤ d.maxG * Audit.bit (x.generationMode t)"),
        ("M4","充电与发电互斥","∀ t, (Audit.bit (x.chargeMode t) : ℝ) + Audit.bit (x.generationMode t) ≤ 1"),
        ("M5","储能状态递推","∀ t : Fin p, x.energy t.succ = x.energy t.castSucc + d.chargeFactor*x.charge t - d.generationFactor*x.generate t"),
        ("M6","初始储能上下界","d.low ≤ x.energy 0 ∧ x.energy 0 ≤ d.high"),
        ("M7","充电后不得超过储能上界","∀ t : Fin p, x.energy t.castSucc + d.chargeFactor*x.charge t ≤ d.high"),
        ("M8","发电后不得低于储能下界","∀ t : Fin p, d.low ≤ x.energy t.castSucc - d.generationFactor*x.generate t"),
        ("M9","充电和发电功率非负","∀ t, 0 ≤ x.charge t ∧ 0 ≤ x.generate t"),
        ("M11","可选期末储能目标约束","d.target.isSome = true → x.energy 0 + (∑ t, (d.chargeFactor*x.charge t - d.generationFactor*x.generate t)) = d.target.getD 0"),
    ]:
        rows[tag]="constraint",[label],term
    rows["objective"]="objective",["发电收益扣除充电费用"],"(∑ t, d.revenue t * x.generate t) - (∑ t, d.fee t * x.charge t)"
    coverage=("StorageScore.paperFeasible","StorageScore.paperValue","WholeReference.model",
              "P0062.Reference","P0062.Boxes","P0062.Modes","P0062.Dynamics","P0062.Initial",
              "P0062.RunBounds","P0062.Nonneg","P0062.reg","P0062.delta",
              "StorageScore.data","StorageScore.plan","StorageScore.allPeriod","StorageScore.prefixFin",
              "StorageScore.optRule","StorageScore.extNow","StorageScore.extPrevious","StorageScore.extNext",
              "StorageScore.extStart","forall_and")
    substitutions = ("StorageScore.firstTime","StorageScore.before","StorageScore.afterTime","Audit.bit")
    supporting = Path(__file__).with_name("submit_storage_lemmas.lean").read_text(encoding="utf-8")
    # One legal generating period, with unit initial energy and revenue.
    point = ("1","⟨fun _ => 1,fun _ => 0,0,1,0,1,0,1,1,1,none⟩",
             "(⟨fun _ => 0,fun _ => 1,fun t => if t.val = 0 then 1 else 0,"
             "fun _ => false,fun _ => true⟩ : Plan 1)")
    fixed = (point[0], "⟨fun _ => 1,fun _ => 0,0,1,0,1,0,1,1,1,some 1⟩", point[2])
    # M2/M3 and M7/M8 are stored together under a period quantifier in the
    # archive. Establish each local decomposition before reassociating rows.
    basic=["StorageScore.data","StorageScore.plan","StorageScore.extNow","StorageScore.extPrevious",
           "StorageScore.extNext","StorageScore.extStart","StorageScore.allPeriod","forall_and","and_assoc"]
    groups=[("Boxes",[0,1]),("Modes",[2]),("Dynamics",[3]),("Initial",[4]),("RunBounds",[5,6]),("Nonneg",[7])]
    checks=["  change (WholeReference.model p).feasible d x ↔ _","  rw [StorageScore.paperFeasible]",
            "  unfold P0062.Reference"]
    for group, ids in groups:
        names=[f"gold{i}" for i in ids]
        rhs=" ∧ ".join(f"{name} p d x" for name in names)
        checks += [f"  have cov{group} : P0062.{group} (StorageScore.data d) (StorageScore.plan x) ↔ {rhs} := by",
                   f"    simp only [{', '.join(['P0062.'+group,*basic,*names])}]"]
    checks += ["  rw ["+", ".join("cov"+group for group,_ in groups)+"]",
               "  simp only [and_assoc, gold8, StorageScore.optRule, P0062.delta, StorageScore.prefixFin, "
               "StorageScore.data, StorageScore.plan, StorageScore.extStart, StorageScore.extNow]"]
    source_proofs={"constraint":"\n".join(checks),"objective":
                   "  change (WholeReference.model p).value d x = _\n  rw [StorageScore.paperValue]\n"
                   "  simp only [P0062.reg, StorageScore.data, StorageScore.plan, StorageScore.prefixFin, "
                   "StorageScore.extNow, gold9]"}
    return profile(AXES,fields,rows,coverage+substitutions,(fixed,point),supporting_lemmas=supporting,
                   cover_unfold=coverage,cover_proofs=source_proofs,row_simp=substitutions,
                   witness_simp=substitutions)


def storage_sample():
    def at(k,*i): return ["at",k,*i]
    def bit(k): return ["if",["eq",at(k,"t"),["bool",True]],1,0]
    def every(x): return ["all","t","period",x]
    def state(index):
        return ["sum","h","time",["ifProp",["eq",["indexValue","h"],index],at("energy","h"),0]]
    clock=["indexValue","t"]
    charge,generate=at("charge","t"),at("generate","t")
    incoming=["mul",at("chargeFactor"),charge]
    outgoing=["mul",at("generationFactor"),generate]
    last = ["add",state(0),["sum","t","period",["sub",incoming,outgoing]]]
    terms=[
        ("充电模式功率区间",every(["and",["le",["mul",at("minP"),bit("chargeMode")],charge],["le",charge,["mul",at("maxP"),bit("chargeMode")]]])),
        ("发电模式功率区间",every(["and",["le",["mul",at("minG"),bit("generationMode")],generate],["le",generate,["mul",at("maxG"),bit("generationMode")]]])),
        ("充电与发电互斥",every(["le",["add",bit("chargeMode"),bit("generationMode")],1])),
        ("储能状态递推",every(["eq",state(["add",clock,1]),["sub",["add",state(clock),incoming],outgoing]])),
        ("初始储能上下界",["and",["le",at("low"),state(0)],["le",state(0),at("high")]]),
        ("充电后不得超过储能上界",every(["le",["add",state(clock),incoming],at("high")])),
        ("发电后不得低于储能下界",every(["le",at("low"),["sub",state(clock),outgoing]])),
        ("充电和发电功率非负",every(["and",["le",0,charge],["le",0,generate]])),
        ("可选期末储能目标约束",["implies",["hasValue",at("target")],["eq",last,["valueOr",at("target"),0]]]),
        ("发电收益扣除充电费用",["sub",["sum","t","period",["mul",at("revenue","t"),generate]],
                           ["sum","t","period",["mul",at("fee","t"),charge]]]),
    ]
    return dict(version="formula-meaning-1",sense="max",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=[dict(id=k,meaning=m,axes=a,sort=s,kind="decision" if k in DECISIONS else "input")
                         for k,(m,a,s) in FIELDS.items()],formulas=[dict(id=f"s{i}",meaning=m,expr=e,
                    kind="objective" if i==len(terms)-1 else "constraint") for i,(m,e) in enumerate(terms)])
