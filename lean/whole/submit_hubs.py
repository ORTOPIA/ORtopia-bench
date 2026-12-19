"""Directed capacitated freight hubs P0063, corresponding to M1–M11."""
AXES={"node":(["运输节点"],"p.nodes"),"hub":(["候选枢纽"],"p.hubs"),"service":(["服务种类"],"p.services")}
FIELDS={
    "node":("候选枢纽对应的不同运输节点","hub","embedding:node","d.node"),
    "origin":("始发货量","node","number","d.origin"),"demand":("节点间需求","node node","number","d.demand"),
    "capacity":("枢纽处理能力","hub","number","d.capacity"),"upper":("有向服务容量","hub hub service","number","d.upper"),
    "fixed":("开设枢纽固定费用","hub","number","d.fixed"),"assignCost":("节点分配费用","node hub","number","d.assignCost"),
    "dist":("有向枢纽距离","hub hub","number","d.dist"),"beta":("开设有向服务的距离费用系数","hub hub service","number","d.beta"),
    "alpha":("有向运输流量的距离费用系数","hub hub service","number","d.alpha"),
    "assignment":("节点分配给枢纽","node hub","bool","x.assignment"),"service":("有向服务开设状态","hub hub service","bool","x.service"),
    "flow":("按始发节点区分的有向服务流量","node hub hub service","number","x.flow"),
}
DECISIONS={"assignment","service","flow"}


def hub_profile(profile):
    symbols={k:([m],axes.split(),"decision" if k in DECISIONS else "input",sort,access)
             for k,(m,axes,sort,access) in FIELDS.items()}
    rows={}
    for tag,meaning,expr in [
        ("M2","每个节点恰好分给一个枢纽","∀ i, (∑ k, (Audit.bit (x.assignment i k) : ℝ)) = 1"),
        ("M3","只能分配给开启的枢纽","∀ i k, (Audit.bit (x.assignment i k) : ℝ) ≤ Audit.bit (x.assignment (d.node k) k)"),
        ("M4","枢纽处理能力约束","∀ k, (∑ i, d.origin i * Audit.bit (x.assignment i k)) ≤ d.capacity k * Audit.bit (x.assignment (d.node k) k)"),
        ("M5","开启的不同枢纽间至少开设一种服务","∀ k l, k ≠ l → (∑ t, (Audit.bit (x.service k l t) : ℝ)) ≥ Audit.bit (x.assignment (d.node k) k) + Audit.bit (x.assignment (d.node l) l) - 1"),
        ("M6","分货点始发流量平衡","∀ i k, (∑ t, ∑ l, x.flow i k l t) = d.origin i * Audit.bit (x.assignment i k)"),
        ("M7","到货点流量平衡","∀ i k, (∑ t, ∑ l, x.flow i l k t) = ∑ j, d.demand i j * Audit.bit (x.assignment j k)"),
        ("M8","不同枢纽间每种服务的运力约束","∀ t k l, k ≠ l → (∑ i, x.flow i k l t) ≤ d.upper k l t * Audit.bit (x.service k l t)"),
        ("M11","有向服务流量非负","∀ i k l t, 0 ≤ x.flow i k l t"),
    ]:
        rows[tag]="constraint",[meaning],expr
    rows["objective"]="objective",["枢纽分配和有向运输总费用"],"P0063.referenceCost d x.assignment x.service x.flow"
    lemma="""theorem hubFiniteSum (n : Nat) (f : Fin n → ℝ) : Audit.total n f = ∑ i, f i := by
  induction n with
  | zero => simp [Audit.total]
  | succ n ih =>
    rw [Audit.total, ih, Fin.sum_univ_castSucc]
"""
    data = "⟨fun k => k,fun _ _ h => h,fun _ => 1,fun _ _ => 1,fun _ => 1,fun _ _ _ => 1,fun _ => 1," +           "fun _ _ => 0,fun _ _ => 1,fun _ _ _ => 0,fun _ _ _ => 1⟩"
    point = ("(⟨1,1,1⟩ : Parameter)",data,"(⟨fun _ _ => true,fun _ _ _ => false,fun _ _ _ _ => 1⟩ : Plan ⟨1,1,1⟩)")
    return profile(AXES,symbols,rows,("WholeReference.model","P0063.reference","P0063.referenceCost","P0063.baseCost",
                   "hubFiniteSum","Audit.bit"),(point,),supporting_lemmas=lemma,
                   row_simp=("hubFiniteSum","P0063.referenceCost","P0063.baseCost","Audit.bit"),
                   embeddings={"node":"fun {a b} h => d.distinctNodes a b h"})


def hub_sample():
    def at(k,*args): return ["at",k,*args]
    def bit(k,*args): return ["if",["eq",at(k,*args),["bool",True]],1,0]
    def opened(k): return bit("assignment",at("node",k),k)
    def bind(op,indices,term):
        for i in reversed(indices):
            term=[op,i,{"i":"node","j":"node","l":"hub","k":"hub","t":"service"}[i],term]
        return term
    def every(ix,e): return bind("all",ix,e)
    def total(ix,e): return bind("sum",ix,e)
    def weighted(*args):
        value=args[0]
        for term in args[1:]: value=["mul",value,term]
        return value
    different=["not",["idxEq","k","l"]]
    assign=bit("assignment","i","k")
    ship=at("flow","i","k","l","t")
    use=bit("service","k","l","t")
    fixed=total("k",weighted(at("fixed","k"),opened("k")))
    allocation=total("ik",weighted(at("assignCost","i","k"),assign))
    service=total("tkl",weighted(at("dist","k","l"),at("beta","k","l","t"),use))
    variable=total("tkli",weighted(at("dist","k","l"),at("alpha","k","l","t"),ship))
    formulas=[
        ("每个节点恰好分给一个枢纽",every("i",["eq",total("k",assign),1])),
        ("只能分配给开启的枢纽",every("ik",["le",assign,opened("k")])),
        ("枢纽处理能力约束",every("k",["le",total("i",weighted(at("origin","i"),assign)),weighted(at("capacity","k"),opened("k"))])),
        ("开启的不同枢纽间至少开设一种服务",every("kl",["implies",different,["ge",total("t",use),["sub",["add",opened("k"),opened("l")],1]]])),
        ("分货点始发流量平衡",every("ik",["eq",total("tl",ship),weighted(at("origin","i"),assign)])),
        ("到货点流量平衡",every("ik",["eq",total("tl",at("flow","i","l","k","t")),total("j",weighted(at("demand","i","j"),bit("assignment","j","k")))])),
        ("不同枢纽间每种服务的运力约束",every("tkl",["implies",different,["le",total("i",ship),weighted(at("upper","k","l","t"),use)]])),
        ("有向服务流量非负",every("iklt",["le",0,ship])),
        ("枢纽分配和有向运输总费用",["add",["add",["add",fixed,allocation],service],variable]),
    ]
    declarations=[]
    for k,(m,a,sort,_) in FIELDS.items():
        symbol=dict(id=k,meaning=m,axes=a.split(),kind="decision" if k in DECISIONS else "input",sort=sort)
        if sort.startswith("embedding:"):
            symbol.update(sort="embedding",target_axis="node")
        declarations.append(symbol)
    return dict(version="formula-meaning-1",axes={k:v[0][0] for k,v in AXES.items()},symbols=declarations,sense="min",
                formulas=[dict(id=f"r{i}",meaning=m,expr=e,kind="objective" if i==len(formulas)-1 else "constraint")
                          for i,(m,e) in enumerate(formulas)])
