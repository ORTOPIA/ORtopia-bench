"""P0215 mine schedules and port quality, including the four original auxiliary coordinates."""
from copy import deepcopy
from pathlib import Path

AXES={"mine":(["矿山"],"p.mines"),"port":(["装运港口"],"p.ports"),"size":(["矿石粒度"],"p.sizes"),
      "quality":(["矿石质量属性"],"p.attributes"),"time":(["规划时段"],"p.periods"),
      "schedule":(["该矿山候选开采方案"],"p.schedules","mine"),
      "product":(["该港口该粒度的产品"],"p.products","port","size")}
FIELDS={
 "earliest":("到港时段对应的最早生产期","time","index:time","d.earliest"),
 "latest":("生产时段对应的最迟到港期","time","index:time","d.latest"),
 "qualityWeight":("质量惩罚权重","","number","d.qualityWeight"),"scheduleWeight":("开采方案价值权重","","number","d.scheduleWeight"),
 "conversion":("运量的吨数转换因子","","number","d.conversion"),
 "scheduleValue":("各矿山候选开采方案价值","mine schedule","number","d.scheduleValue"),
 "capacity":("各港口逐期接收能力","port time","number","d.capacity"),"penalty":("各质量属性偏差罚系数","quality","number","d.penalty"),
 "upper":("港口产品属性上限","port size product quality time","number","d.upper"),
 "lower":("港口产品属性下限","port size product quality time","number","d.lower"),
 "production":("各开采方案逐粒度逐期产量","mine schedule size time","number","d.production"),
 "composition":("开采方案各粒度逐期属性成分","mine schedule size quality time","number","d.composition"),
 "select":("是否选择该矿山的开采方案","mine schedule","bool","x.plan.select"),
 "route":("由特定矿山方案生产期调拨至港口产品到货期的矿量","port size product mine schedule time time","number","x.plan.route"),
 "upperGap":("超过质量上限的有符号偏差","port size product quality time","number","x.upperGap"),
 "lowerGap":("低于质量下限的有符号偏差","port size product quality time","number","x.lowerGap"),
 "upperDeviation":("超过质量上限偏差的正部","port size product quality time","number","x.upperDeviation"),
 "lowerDeviation":("低于质量下限偏差的正部","port size product quality time","number","x.lowerDeviation"),
}


def mine_rows():
    def at(s,*i):return ["at",s,*i]
    def flag():return ["if",["eq",at("select","m","j"),["bool",True]],1,0]
    def bind(op,indices,t):
        for i in reversed(indices):
            axis={"m":"mine","b":"port","l":"size","n":"product","q":"quality","t":"time","u":"time","j":"schedule"}[i]
            if i=="j":t=[op+"In",i,axis,"m",t]
            elif i=="n":t=[op+"In",i,axis,["b","l"],t]
            else:t=[op,i,axis,t]
        return t
    def ev(ix,t):return bind("all",ix,t)
    def su(ix,t):return bind("sum",ix,t)
    def val(idx):return ["indexValue",idx]
    route=at("route","b","l","n","m","j","t","u")
    begins=["le",val(at("earliest","t")),val("u")];before=["le",val("u"),val("t")];ends=["le",val("t"),val(at("latest","u"))]
    def landed(weight):return su("mju",["ifProp",["and",begins,before],["mul",route,weight],0])
    mass=landed(1);amount=landed(at("composition","m","j","l","q","u"))
    def comp(s):return at(s,"b","l","n","q","t")
    totalpenalty=su("blnq",["mul",["mul",at("conversion"),at("penalty","q")],["add",comp("upperDeviation"),comp("lowerDeviation")]])
    selectedValue=su("mj",["mul",flag(),at("scheduleValue","m","j")])
    rows={}
    def put(k,m,e,kind="constraint"):rows[k]=(kind,[m],e)
    put("windows","最早与最迟时段分别包住当前时段",ev("t",["and",["le",val(at("earliest","t")),val("t")],
                                                      ["le",val("t"),val(at("latest","t"))]]),"input")
    put("schedule","每个矿山恰选一个候选方案",ev("m",["eq",su("j",flag()),1]))
    put("capacity","各港口到货期的接收容量",ev("bt",["le",su("ln",["mul",at("conversion"),mass]),at("capacity","b","t")]))
    used=su("bnt",["ifProp",["and",before,ends],["mul",at("conversion"),route],0])
    put("balance","各矿山方案各生产期的产量分配平衡",ev("mjlu",["eq",used,["mul",flag(),at("production","m","j","l","u")]]))
    put("route-domain","调拨量非负",ev("blnmjtu",["le",0,route]))
    put("zero-padding","两个可调拨时间窗并集以外的坐标补零",ev("blnmjtu",["implies",["not",["and",before,["or",begins,ends]]],["eq",route,0]]))
    put("upper-affine","逐港口产品属性质量上偏差定义",ev("blnqt",["eq",comp("upperGap"),["sub",amount,["mul",comp("upper"),mass]]]))
    put("lower-affine","逐港口产品属性质量下偏差定义",ev("blnqt",["eq",comp("lowerGap"),["sub",["mul",comp("lower"),mass],amount]]))
    put("upper-positive","上偏差的正部等式",ev("blnqt",["eq",comp("upperDeviation"),["max",0,comp("upperGap")]]))
    put("lower-positive","下偏差的正部等式",ev("blnqt",["eq",comp("lowerDeviation"),["max",0,comp("lowerGap")]]))
    put("upper-domain","质量上偏差正部变量非负",ev("blnqt",["le",0,comp("upperDeviation")]))
    put("lower-domain","质量下偏差正部变量非负",ev("blnqt",["le",0,comp("lowerDeviation")]))
    put("objective","质量惩罚扣除开采方案价值的总目标",su("t",["sub",["mul",at("qualityWeight"),totalpenalty],
                                                 ["mul",at("scheduleWeight"),selectedValue]]),"objective")
    return rows


def mine_profile(profile):
    fields={k:([m],axes.split(),"decision" if getter.startswith("x.") else "input",sort,getter) for k,(m,axes,sort,getter) in FIELDS.items()}
    rows=mine_rows()
    dims="(⟨1,1,1,1,1,fun _ => 1,fun _ _ => 1⟩ : Parameter)"
    data=("⟨fun t => t,fun t => t,1,1,1,fun _ _ => 1,fun _ _ => 1,fun _ _ _ _ _ => 1,fun _ _ _ _ _ => 0,"
          "fun _ => 1,fun _ _ _ _ => 0,fun _ _ _ _ _ => 0⟩")
    def point(selected):
        return (dims,data,"(⟨⟨fun _ _ => "+selected+",fun _ _ _ _ _ _ _ => 0⟩,fun _ _ _ _ _ => 0,"
                "fun _ _ _ _ _ => 0,fun _ _ _ _ _ => 0,fun _ _ _ _ _ => 0⟩ : MineExpanded.Raw "+dims+")")
    unfolding=("MineExpanded.expanded","MineExpanded.form","MineExpanded.expandedValue","MineExpanded.upperExpr","MineExpanded.lowerExpr",
               "WholeReference.model","WholeReference.legal","WholeReference.feasible","WholeReference.arrivals","WholeReference.bit",
               "Nat.cast_le","Fin.le_iff_val_le_val","forall_and","and_assoc")
    simp=", ".join(("gradingModel",*unfolding,*(f"gold{i}" for i in range(1,12))))
    covers={"input":"  change (∀ t, d.earliest t ≤ t ∧ t ≤ d.latest t) ↔ _\n  simp only [gold0, Nat.cast_le, Fin.le_iff_val_le_val]",
            "constraint":f"  simp only [{simp}]","objective":"  rfl"}
    observer=("obtain ⟨yp,zu,zl,du,dl⟩ := y; have same := hp; change yp = (WITNESS).plan at same; subst yp")
    return profile(AXES,fields,rows,unfolding,(point("false"),point("true")),
                   supporting_lemmas=Path(__file__).with_name("submit_mine_bridge.lean").read_text(encoding="utf8"),
                   coordinate_model="MineExpanded.expanded",coordinate_certificate="MineExpanded.bridge",compare_observation=observer,
                   cover_proofs=covers,witness_simp=("Nat.cast_le",))


def mine_sample():
    declarations=[]
    for k,(m,axes,sort,getter) in FIELDS.items():
        s=dict(id=k,meaning=m,axes=axes.split(),sort=sort,kind="decision" if getter.startswith("x.") else "input")
        if sort.startswith("index:"):s.update(sort="index",target_axis="time")
        declarations.append(s)
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},symbols=declarations,
                formulas=[dict(id=f"m{i}",meaning=label[0],kind=kind,expr=deepcopy(term))
                          for i,(kind,label,term) in enumerate(mine_rows().values())])
