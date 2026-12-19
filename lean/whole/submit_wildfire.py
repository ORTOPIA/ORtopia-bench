"""P0201 node-level power dispatch (12a)–(12o), including distinct line ratings."""
from copy import deepcopy

AXES={"bus":(["电网母线"],"p.buses"),"line":(["输电线路"],"p.lines"),"gen":(["发电机组"],"p.generators")}
FIELDS={
 "fromBus":("线路起点母线","line","index:bus","d.fromBus"),"toBus":("线路终点母线","line","index:bus","d.toBus"),
 "member":("母线所连机组","bus gen","prop","fun b g => g ∈ d.busGenerators b"),
 "priced":("机组是否计入节点发电费用","gen","prop","fun g => g ∈ d.priced"),
 "cost":("机组单位发电成本","gen","number","d.productionCost"),"shedCost":("单位切负荷成本","","number","d.sheddingCost"),
 "demand":("母线用电需求","bus","number","d.demand"),
 "minAngle":("电压相角下界","","number","d.minAngle"),"maxAngle":("电压相角上界","","number","d.maxAngle"),
 "available":("本节点线路可用状态","line","bool","d.available"),"b":("线路电纳","line","number","d.susceptance"),
 "low":("线路绝对最小流量","line","number","d.minFlow"),"high":("线路绝对最大流量","line","number","d.maxFlow"),
 "maxNode":("当前节点线路最大额定流量","line","number","d.nodeMaxFlow"),
 "nominal":("当前节点线路标称额定流量","line","number","d.nominal"),
 "genLow":("机组最小出力","gen","number","d.minPower"),"genHigh":("机组最大出力","gen","number","d.maxPower"),
 "rampUp":("机组向上爬坡限额","gen","number","d.rampUp"),"rampDown":("机组向下爬坡限额","gen","number","d.rampDown"),
 "previous":("父节点机组出力","gen","number","d.parentPower"),
 "angle":("母线电压相角","bus","number","x.angle"),"shed":("母线切负荷量","bus","number","x.shed"),
 "power":("机组实际出力","gen","number","x.power"),"flow":("线路有向潮流","line","number","x.flow"),
 "closed":("线路合闸状态","line","bool","x.closed"),"overload":("线路过载状态","line","bool","x.overloaded"),
}


def wildfire_rows():
    def at(s,*i): return ["at",s,*i]
    def bind(op,i,term): return [op,i,{"i":"bus","l":"line","g":"gen"}[i],term]
    def every(i,e): return bind("all",i,e)
    def summ(i,e): return bind("sum",i,e)
    def bit(s): return ["if",["eq",at(s,"l"),["bool",True]],1,0]
    def in_box(lo,v,hi): return ["and",["le",lo,v],["le",v,hi]]
    def dot_cond(i,c,x):return summ(i,["ifProp",c,x,0])
    theta=at("angle","i");f=at("flow","l");power=at("power","g")
    a,z,o=bit("available"),bit("closed"),bit("overload")
    capacityLo=["mul",at("low","l"),z];capacityHi=["mul",at("high","l"),z]
    gap=["sub",["mul",at("b","l"),["sub",at("angle",at("fromBus","l")),at("angle",at("toBus","l"))]],f]
    big=["abs",["mul",at("b","l"),["sub",at("maxAngle"),at("minAngle")]]]
    band=["mul",["sub",["sub",["rat",2,1],z],a],big]
    extra=["mul",["sub",at("maxNode","l"),at("nominal","l")],o]
    outgoing=dot_cond("l",["idxEq",at("fromBus","l"),"i"],f)
    incoming=dot_cond("l",["idxEq",at("toBus","l"),"i"],f)
    gens=dot_cond("g",at("member","i","g"),power)
    return {
      "12b":("constraint",["各母线相角上下限"],every("i",in_box(at("minAngle"),theta,at("maxAngle")))),
      "12c":("constraint",["母线功率平衡"],every("i",["eq",["add",["add",["sub",outgoing,incoming],gens],at("shed","i")],at("demand","i")])),
      "12d":("constraint",["合闸状态下的潮流区间"],every("l",in_box(capacityLo,f,capacityHi))),
      "12e":("constraint",["合闸受线路可用性限制"],every("l",["le",z,a])),
      "12f":("constraint",["直流潮流方程的开关下界"],every("l",["le",0,["add",gap,band]])),
      "12g":("constraint",["直流潮流方程的开关上界"],every("l",["le",["sub",gap,band],0])),
      "12h":("constraint",["机组出力上下界"],every("g",in_box(at("genLow","g"),power,at("genHigh","g")))),
      "12i":("constraint",["机组向上爬坡"],every("g",["le",["sub",power,at("previous","g")],at("rampUp","g")])),
      "12j":("constraint",["机组向下爬坡"],every("g",["le",["sub",at("previous","g"),power],at("rampDown","g")])),
      "12k":("constraint",["线路过载放宽正方向额定容量"],every("l",["le",["sub",f,extra],at("nominal","l")])),
      "12l":("constraint",["线路过载放宽负方向额定容量"],every("l",["le",["sub",0,at("nominal","l")],["add",f,extra]])),
      "12m":("constraint",["发电量非负"],every("g",["le",0,power])),
      "12n":("constraint",["切负荷量非负"],every("i",["le",0,at("shed","i")])),
      "objective":("objective",["节点发电与切负荷总成本"],
          ["add",dot_cond("g",at("priced","g"),["mul",at("cost","g"),power]),
           summ("i",["mul",at("shedCost"),at("shed","i")])]),
    }


def wildfire_profile(profile):
    syms={k:([label],axes.split(),"decision" if accessor.startswith("x.") else "input",sort,accessor)
          for k,(label,axes,sort,accessor) in FIELDS.items()}
    lemma="""theorem dispatchSubset {n : Nat} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  classical
  rw [← Finset.sum_filter]
  simp
"""
    witness=("(⟨2,1,1⟩ : Parameter)",
        "⟨fun _ => 0,fun _ => 1,fun i => if i.val=0 then Finset.univ else ∅,Finset.univ,fun _ => 1,1,"
        "fun i => if i.val=0 then 1 else 0,0,1,"
        "fun _ => false,fun _ => 1,fun _ => -1,fun _ => 1,fun _ => 1,fun _ => 1,"
        "fun _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 0⟩",
        "(⟨fun i => if i.val=0 then 1 else 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => false,fun _ => false⟩ : Plan ⟨2,1,1⟩)")
    simplify=("WholeReference.model","WholeReference.feasible","WholeReference.bit","dispatchSubset",
              "forall_and","div_one","zero_sub","ge_iff_le")
    defs=", ".join(("gradingModel",*simplify,*(f"gold{i}" for i in range(13))))
    source_order="⟨⟨amin,amax,shed⟩,balance,⟨power,pmin,pmax,up,down⟩,fmin,fmax,avail,lower,upper,pos,neg⟩"
    paper_order="⟨⟨amin,amax⟩,balance,⟨fmin,fmax⟩,avail,lower,upper,⟨pmin,pmax⟩,up,down,pos,neg,power,shed⟩"
    cover=f"  simp only [{defs}]\n  constructor\n  · rintro {source_order}\n    exact {paper_order}\n  · rintro {paper_order}\n    exact {source_order}"
    return profile(AXES,syms,wildfire_rows(),simplify,(witness,),supporting_lemmas=lemma,
                   cover_proofs={"constraint":cover})


def wildfire_sample():
    rows=wildfire_rows()
    symbols=[]
    for k,(label,axes,sort,accessor) in FIELDS.items():
        decl=dict(id=k,meaning=label,axes=axes.split(),kind="decision" if accessor.startswith("x.") else "input",sort=sort)
        if sort.startswith("index:"): decl.update(sort="index",target_axis="bus")
        symbols.append(decl)
    doc=dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},symbols=symbols,
             formulas=[dict(id=f"f{i}",kind=kind,meaning=label[0],expr=deepcopy(e)) for i,(kind,label,e) in enumerate(rows.values())])
    # Reverse the objective's two cost summands without changing the value.
    objective=doc["formulas"][-1]["expr"]
    objective[1],objective[2]=objective[2],objective[1]
    return doc
