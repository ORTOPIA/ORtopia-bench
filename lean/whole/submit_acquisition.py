"""P0044 objective uncertainty, exact finite binary-policy reformulation EC.12."""
from copy import deepcopy
AXES={
    "x":(["第一阶段行动"],"p.actions"),"u":(["不确定系数及观测信号"],"p.signals"),
    "y":(["补救行动"],"p.recourse"),"k":(["候选补救策略"],"p.policies"),
    "r":(["不确定集合不等式"],"p.uncertaintyRows"),"h":(["资源要求"],"p.requirements"),
}
FIELDS={
    "allowedX":("第一阶段决策允许集合","","binary-vector-set:x"),
    "allowedW":("观测决策允许集合","","binary-vector-set:u"),
    "allowedY":("补救决策允许集合","","binary-vector-set:y"),
    "a":("不确定集合不等式系数","r u","number"),"b":("不确定集合不等式右端","r","number"),
    "firstCost":("第一阶段行动的不确定成本","u x","number"),"signalCost":("信息采集的不确定成本","u u","number"),
    "recourseCost":("补救行动的不确定成本","u y","number"),"firstUse":("第一阶段资源消耗","h x","number"),
    "signalUse":("采集信息资源消耗","h u","number"),"recourseUse":("补救行动资源消耗","h y","number"),
    "capacity":("资源要求的上界","h","number"),"bigM":("线性化大常数","","number"),
    "first":("第一阶段是否执行各行动","x","bool"),"acquire":("是否采集各信号","u","bool"),
    "recourse":("该策略是否执行各补救行动","k y","bool"),"alpha":("各策略的混合权重","k","number"),
    "beta":("第一阶段不确定集合对偶乘子","r","number"),"policyBeta":("每个策略的不确定集合对偶乘子","k r","number"),
    "gamma":("各策略的不确定系数乘子","k u","number"),"activeGamma":("信息采集激活后的乘子","k u","number"),
    "weightedFirst":("按策略权重缩放的第一阶段行动","k x","number"),
    "weightedAcquire":("按策略权重缩放的观测决策","k u","number"),
    "weightedRecourse":("按策略权重缩放的补救行动","k y","number"),
}
OUTPUTS={"first","acquire","recourse","alpha","beta","policyBeta","gamma","activeGamma","weightedFirst","weightedAcquire","weightedRecourse"}


def acquisition_rows():
    rows={}
    def at(s,*i): return ["at",s,*i]
    def bit(s,*i): return ["if",["eq",at(s,*i),["bool",True]],1,0]
    def bind(op,vs,t):
        for i in reversed(vs):
            t=[op,i,{"j":"u","i":"u","a":"x","z":"y","k":"k","r":"r","h":"h"}[i],t]
        return t
    def every(ix,t):return bind("all",ix,t)
    def tot(ix,t):return bind("sum",ix,t)
    def dot(ix,c,v):return tot(ix,["mul",c,v])
    def add(tag,label,term):rows[tag]=("constraint",[label],term)
    rows["Mpositive"]=("input",["大常数非负"],["le",0,at("bigM")])
    add("setX","第一阶段行动属于允许集合",["inVectorSet","allowedX","a","x",at("first","a")])
    add("setW","观测决策属于允许集合",["inVectorSet","allowedW","i","u",at("acquire","i")])
    add("setY","每项策略的补救向量属于允许集合",every("k",["inVectorSet","allowedY","z","y",at("recourse","k","z")]))
    add("alpha","策略混合权重非负",every("k",["le",0,at("alpha","k")]))
    add("beta","第一阶段对偶乘子非负",every("r",["le",0,at("beta","r")]))
    add("policyBeta","各策略对偶乘子非负",every("kr",["le",0,at("policyBeta","k","r")]))
    add("weightSum","策略混合权重之和等于一",["eq",tot("k",at("alpha","k")),1])
    add("balance","第一阶段对偶平衡",every("i",["eq",dot("r",at("a","r","i"),at("beta","r")),tot("k",at("activeGamma","k","i"))]))
    rhs=["add",["add",dot("a",at("firstCost","i","a"),at("weightedFirst","k","a")),
              dot("j",at("signalCost","i","j"),at("weightedAcquire","k","j"))],
              dot("z",at("recourseCost","i","z"),at("weightedRecourse","k","z"))]
    add("policyBalance","各策略对偶平衡",every("ki",["eq",["add",dot("r",at("a","r","i"),at("policyBeta","k","r")),at("activeGamma","k","i")],rhs]))
    use=["add",["add",dot("a",at("firstUse","h","a"),bit("first","a")),dot("i",at("signalUse","h","i"),bit("acquire","i"))],
         dot("z",at("recourseUse","h","z"),bit("recourse","k","z"))]
    add("resources","各策略联合资源使用上界",every("kh",["le",use,at("capacity","h")]))
    for name,field,sym,idx,label in [("x","weightedFirst","first","a","缩放第一阶段行动"),
                                   ("w","weightedAcquire","acquire","i","缩放观测决策"),
                                   ("y","weightedRecourse","recourse","z","缩放补救行动")]:
        v=at(field,"k",idx)
        b=bit(sym,"k",idx) if name=="y" else bit(sym,idx)
        alpha=at("alpha","k")
        for tag,text,term in [("nonneg","非负",["le",0,v]),("binaryBound","受原二元行动限制",["le",v,b]),
                             ("weightBound","受权重上界限制",["le",v,alpha]),("productBound","乘积下界",["le",["add",["sub",alpha,1],b],v])]:
            add(name+"-"+tag,label+text,every("k"+idx,term))
    a=bit("acquire","i");m=at("bigM");v=at("activeGamma","k","i");gamma=at("gamma","k","i")
    ma=["mul",m,a];off=["mul",m,["sub",1,a]]
    for t,l,tr in [("onUpper","激活乘子的原乘子上界",["le",v,["add",gamma,off]]),
                   ("offUpper","未观测时的乘子上界",["le",v,ma]),
                   ("offLower","未观测时的乘子下界",["le",["sub",0,ma],v]),
                   ("onLower","激活乘子的原乘子下界",["le",["sub",gamma,off],v])]:
        add(t,l,every("ki",tr))
    rows["objective"]=("objective",["第一阶段与各策略不确定集合对偶费用之和"],
        ["add",dot("r",at("b","r"),at("beta","r")),dot("kr",at("b","r"),at("policyBeta","k","r"))])
    return rows


def acquisition_profile(profile):
    syms={k:([label],axes.split(),"decision" if k in OUTPUTS else "input",sort,("x." if k in OUTPUTS else "d.")+k)
          for k,(label,axes,sort) in FIELDS.items()}
    # The source places the four facets of each product underneath the same
    # quantifiers. Expose its private weightRow by definitional equality.
    groups=[f"gold{i} p d x" for i in range(1,11)]
    flag=lambda t: f"(if {t} then (1 : ℝ) else 0)"
    for field,test in [("weightedFirst","x.first j"),("weightedAcquire","x.acquire j"),("weightedRecourse","x.recourse k j")]:
        v=f"x.{field} k j"; a="x.alpha k"; b=flag(test)
        groups.append(f"(∀ k j, 0 ≤ {v} ∧ {v} ≤ {b} ∧ {v} ≤ {a} ∧ {a}-1+{b} ≤ {v})")
    v="x.activeGamma k i";a=flag("x.acquire i");gam="x.gamma k i";off=f"d.bigM*(1-{a})"
    groups.append(f"(∀ k i, {v} ≤ {gam}+{off} ∧ {v} ≤ d.bigM*{a} ∧ -(d.bigM*{a}) ≤ {v} ∧ {gam}-{off} ≤ {v})")
    change=" ∧ ".join(groups)
    defs=", ".join(f"gold{i}" for i in range(11,27))
    cover=f"  change ({change}) ↔ _\n  simp only [{defs}, forall_and, zero_sub, and_assoc]"
    dims="(⟨1,1,1,1,1,1⟩ : Parameter)"
    def data(allowed):
        return (f"⟨{allowed},fun _ => True,fun _ => True,fun _ _ => 0,fun _ => 1,"
                "fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 1,1⟩")
    sol=("(⟨fun _ => false,fun _ => false,fun _ _ => false,fun _ => 1,fun _ => 1,"
         "fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩ : Plan ⟨1,1,1,1,1,1⟩)")
    return profile(AXES,syms,acquisition_rows(),("WholeReference.model",),
                   ((dims,data("fun assignment => assignment 0 = true"),sol),(dims,data("fun _ => True"),sol)),
                   cover_proofs={"constraint":cover},witness_simp=("zero_sub",))


def acquisition_sample():
    rows=acquisition_rows();decls=[]
    for k,(label,axes,sort) in FIELDS.items():
        decl=dict(id=k,meaning=label,axes=axes.split(),kind="decision" if k in OUTPUTS else "input",sort=sort)
        if sort.startswith("binary-vector-set:"):decl.update(sort="binary-vector-set",vector_axis=sort.split(":")[1])
        decls.append(decl)
    doc=dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},symbols=decls,
             formulas=[dict(id=f"q{i}",meaning=label[0],kind=kind,expr=deepcopy(term)) for i,(kind,label,term) in enumerate(rows.values())])
    obj=doc["formulas"][-1]["expr"]
    obj[1],obj[2]=obj[2],obj[1]
    return doc
