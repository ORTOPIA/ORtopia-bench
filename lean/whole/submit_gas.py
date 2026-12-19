"""P0213 hydraulic core with five independent auxiliary fields and explicit supplied costs."""
from copy import deepcopy
from pathlib import Path
from .submit_source_rows import Clause, ITE_LEMMA, coverage, expand

AXES={"node":(["气网节点"],"p.nodes"),"arc":(["气网有向弧"],"p.arcs"),"term":(["五项实例给定成本函数"],"5")}
FIELDS={
    "internal":("节点是否为内部节点","node","prop","fun i => d.kind i = .internal"),
    "tail":("有向弧的起点","arc","index:node","d.tail"),
    "head":("有向弧的终点","arc","index:node","d.head"),
    "pipe":("弧是否属于管道集合","arc","bool","d.pipe"),
    "resistor":("弧是否属于非线性阻力元件集合","arc","bool","d.resistor"),
    "pipePressureCoef":("管道的压力平方系数","arc","number","d.pipePressureCoef"),
    "pipeFlowCoef":("管道的有符号流量平方系数","arc","number","d.pipeFlowCoef"),
    "resistorCoef":("非线性阻力元件的阻力系数","arc","number","d.resistorCoef"),
    "pressureLo":("节点压力下限","node","number","d.pressureLo"),
    "pressureHi":("节点压力上限","node","number","d.pressureHi"),
    "nominationLo":("非内部节点供应或需求下限","node","number","d.nominationLo"),
    "nominationHi":("非内部节点供应或需求上限","node","number","d.nominationHi"),
    "flowLo":("有向弧流量下限","arc","number","d.flowLo"),
    "flowHi":("有向弧流量上限","arc","number","d.flowHi"),
    "cost":("由实例指定的压力、节点供应和弧流量成本函数","term","vector-function:node,node,arc",
            "fun k ps qs fs => d.component k ⟨ps,qs,fs⟩"),
    "pressure":("节点的实际压力","node","number","x.plan.pressure"),
    "nomination":("节点的净供应量","node","number","x.plan.nomination"),
    "flow":("弧上的有符号流量","arc","number","x.plan.flow"),
    "flowAbs":("弧流量绝对值辅助量","arc","number","x.flowAbs"),
    "flowProduct":("流量与流量绝对值乘积辅助量","arc","number","x.flowProduct"),
    "pressureDiff":("阻力元件两端压力差辅助量","arc","number","x.pressureDiff"),
    "pressureAbs":("压力差绝对值辅助量","arc","number","x.pressureAbs"),
    "pressureProduct":("压力差与其绝对值乘积辅助量","arc","number","x.pressureProduct"),
}


def gas_rows():
    def at(s,*ix): return ["at",s,*ix]
    def all_(axis,e): return ["all","a" if axis=="arc" else "i",axis,e]
    def edge(k): return at(k,"a")
    def node(k): return at(k,"i")
    def yes(s): return ["eq",edge(s),["bool",True]]
    def bounds(k,m,v,lo,hi):
        return ["and",Clause(k+"-lo",m+"下界",["le",lo,v]),Clause(k+"-hi",m+"上界",["le",v,hi])]
    def total(endpoint):
        return ["sum","a","arc",["ifProp",["idxEq",edge(endpoint),"i"],edge("flow"),0]]
    tail=at("pressure",edge("tail"));head=at("pressure",edge("head"))
    pt=["powNat",tail,2];ph=["powNat",head,2]
    abs_q=edge("flowAbs");prod_q=edge("flowProduct");dp=edge("pressureDiff");ap=edge("pressureAbs");pp=edge("pressureProduct")
    shape=["and",
        all_("node",bounds("pressure","节点压力",node("pressure"),node("pressureLo"),node("pressureHi"))),
        all_("node",["ifProp",node("internal"),
                     Clause("internal","内部节点净供应补零",["eq",node("nomination"),0]),
                     bounds("nomination","外部节点净供应量",node("nomination"),node("nominationLo"),node("nominationHi"))]),
        all_("node",Clause("balance","净出流等于节点净供应量",
                           ["eq",["sub",total("tail"),total("head")],node("nomination")])),
        all_("arc",bounds("flow","有向弧流量",edge("flow"),edge("flowLo"),edge("flowHi"))),
        all_("arc",["implies",["or",yes("pipe"),yes("resistor")],["and",
                         Clause("flowabs","管道和阻力元件上的流量绝对值等式",["eq",abs_q,["abs",edge("flow")]]),
                         Clause("flowproduct","流量与绝对值乘积等式",["eq",prod_q,["mul",abs_q,edge("flow")]]),
                         Clause("flowabs-domain","流量绝对值辅助量非负",["le",0,abs_q])]]),
        all_("arc",["implies",yes("pipe"),Clause("pipe","管道流量压力物理方程",
            ["eq",ph,["sub",["mul",edge("pipePressureCoef"),pt],["mul",edge("pipeFlowCoef"),prod_q]]])]),
        all_("arc",["implies",yes("resistor"),["and",
            Clause("difference","阻力元件沿弧方向的压力差等式",["eq",dp,["sub",tail,head]]),
            Clause("pressureabs","阻力元件的压力差绝对值等式",["eq",ap,["abs",dp]]),
            Clause("pressureproduct","压力差与其绝对值的乘积等式",["eq",pp,["mul",ap,dp]]),
            Clause("pressureabs-domain","压力差绝对值辅助量非负",["le",0,ap]),
            Clause("resistor","非线性阻力元件流量压力方程",["eq",["add",["sub",pt,ph],pp],
                    ["mul",["mul",["rat",2,1],edge("resistorCoef")],prod_q]])]])]
    rows,tree=expand("constraint",shape)
    args=[["i","node",node("pressure")],["i","node",node("nomination")],["a","arc",edge("flow")]]
    rows["objective"]=("objective",["对同一组物理变量求值的五项成本总和"],
                       ["sum","k","term",["applyVectors",at("cost","k"),*args]])
    return rows,tree


def gas_profile(profile):
    rows,tree=gas_rows()
    fields={k:([m],axes.split(),"decision" if code.startswith("x.") else "input",sort,code)
            for k,(m,axes,sort,code) in FIELDS.items()}
    defs=("GasExpanded.expanded","GasExpanded.form","GasExpanded.delta","div_one")
    # A pressure-dependent instance distinguishes swapping two same-shaped function arguments.
    dims="(⟨2,1⟩ : Parameter)"
    data=("(⟨fun _ => .internal,fun _ => 0,fun _ => 1,fun _ => true,fun _ => false,fun _ => 1,"
          "fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 2,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,"
          f"fun _ z => z.pressure 0⟩ : Input {dims})")
    x=f"(⟨⟨fun _ => 1,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩ : GasExpanded.Raw {dims})"
    bridge=Path(__file__).with_name("submit_gas_bridge.lean").read_text(encoding="utf8")
    observer="obtain ⟨yp,t,r,diff,w,hh⟩ := y; have same := hp; change yp = (WITNESS).plan at same; subst yp"
    return profile(AXES,fields,rows,defs,((dims,data,x),),supporting_lemmas=ITE_LEMMA+bridge,
            coordinate_model="GasExpanded.expanded",coordinate_certificate="GasExpanded.bridge",compare_observation=observer,
            source_shapes={"constraint":tree},cover_proofs={"constraint":coverage("constraint",range(len(rows)-1),defs)},
            witness_simp=("div_one",))


def gas_sample():
    declarations=[]
    for k,(m,axes,sort,code) in FIELDS.items():
        s=dict(id=k,meaning=m,axes=axes.split(),kind="decision" if code.startswith("x.") else "input",sort=sort)
        if sort.startswith("index:"):s.update(sort="index",target_axis="node")
        if sort.startswith("vector-function:"):s.update(sort="vector-function",argument_axes=["node","node","arc"])
        declarations.append(s)
    rows,_=gas_rows()
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},symbols=declarations,
                formulas=[dict(id=f"g{i}",meaning=m[0],kind=kind,expr=deepcopy(e)) for i,(kind,m,e) in enumerate(rows.values())])
