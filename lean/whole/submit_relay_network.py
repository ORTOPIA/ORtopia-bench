"""P0164 drone relay network. A node number encodes the disjoint union of hubs and stations."""
from copy import deepcopy


AXES = {
    "hubs": (["配送枢纽"], "p.hubs"),
    "stations": (["候选中继充电站"], "p.stations"),
    "demands": (["需求点"], "p.demands"),
    "arcs": (["有向航段"], "p.arcs"),
    "nodes": (["枢纽与候选站的全体节点"], "p.hubs + p.stations"),
}
FIELDS = {
    "hubNode": ("枢纽的全网节点编号", "hubs", "index:nodes", "fun s => relayNode p (.inl s)"),
    "stationNode": ("候选站的全网节点编号", "stations", "index:nodes", "fun i => relayNode p (.inr i)"),
    "origin": ("航段起始节点", "arcs", "index:nodes", "fun e => relayNode p (d.origin e)"),
    "end": ("航段终到候选站", "arcs", "index:stations", "d.destination"),
    "length": ("航段距离", "arcs", "number", "d.length"),
    "radius": ("单次覆盖半径", "", "number", "d.radius"),
    "distance": ("候选站到需求点的距离", "stations demands", "number", "d.demandDistance"),
    "weight": ("飞行目标权重", "", "number", "d.theta"),
    "travelScale": ("飞行距离归一化尺度", "", "number", "d.travelScale"),
    "facilityScale": ("站点数量归一化尺度", "", "number", "d.facilityScale"),
    "active": ("是否启用候选中继充电站", "stations", "bool", "x.active"),
    "attached": ("候选站是否连接到枢纽", "hubs stations", "bool", "x.attached"),
    "used": ("枢纽到候选站的路径是否使用此航段", "hubs stations arcs", "bool", "x.used"),
}
DECISION = {"active", "attached", "used"}


def relay_rows():
    indices = dict(s="hubs", i="stations", n="demands", e="arcs", f="arcs", k="nodes")

    def at(key, *idx):
        return ["at", key, *idx]

    def bind(op, idx, body):
        for i in reversed(idx):
            body = [op, i, indices[i], body]
        return body

    def positive_bool(value):
        return ["eq", value, ["bool", True]]

    def indicator(test, value=1):
        return ["ifProp", test, value, 0]

    def num_bool(value):
        return indicator(positive_bool(value))

    def same(a, b):
        return ["idxEq", a, b]

    def row(key, kind, meaning, idx, body):
        return key, (kind, [meaning], bind("all", idx, body))

    weight = at("weight")
    hub, station = at("hubNode", "s"), at("stationNode", "i")
    start, finish = at("origin", "e"), at("end", "e")
    dest_node = at("stationNode", finish)
    dist, radius = at("length", "e"), at("radius")
    attach = at("attached", "s", "i")
    use = at("used", "s", "i", "e")
    flow = num_bool(use)

    def arc_sum(node, endpoint):
        return bind("sum", "e", indicator(same(endpoint, node), flow))

    supply = ["ifProp",same("k",hub),num_bool(attach),
              ["ifProp",same("k",station),["sub",0,num_bool(attach)],0]]
    travel = bind("sum","sie",["mul",dist,indicator(["and",positive_bool(use),positive_bool(attach)])])
    sites = bind("sum","i",num_bool(at("active","i")))
    return dict([
        row("weight-low","input","飞行目标权重非负","",["le",0,weight]),
        row("weight-high","input","飞行目标权重至多一","",["le",weight,1]),
        row("distance-scale","input","飞行距离尺度严格为正","",["lt",0,at("travelScale")]),
        row("site-scale","input","站点数量尺度严格为正","",["lt",0,at("facilityScale")]),
        row("radius","input","单次覆盖半径非负","",["le",0,radius]),
        row("distance","input","站点到需求点的距离非负","in",["le",0,at("distance","i","n")]),
        row("arc-domain","input","有向航段长度有界且不得为自环","e",
            ["and",["le",0,dist],["le",dist,["mul",["rat",2,1],radius]],["not",same(start,dest_node)]]),
        row("simple-arcs","input","相同起讫点对应同一条有向航段","ef",
            ["implies",["and",same(start,at("origin","f")),same(finish,at("end","f"))],same("e","f")]),
        row("balance","constraint","每个枢纽至候选站的路径在所有节点满足流量守恒","sik",
            ["eq",["sub",arc_sum("k",start),arc_sum("k",dest_node)],supply]),
        row("one-out","constraint","从该枢纽发出的路径航段至多一条","si",["le",arc_sum(hub,start),1]),
        row("open-end","constraint","使用航段须建立连接并启用终到站","sie",
            ["implies",positive_bool(use),["and",positive_bool(attach),positive_bool(at("active",finish))]]),
        row("one-hub","constraint","每个候选站至多连接一个枢纽","i",["le",bind("sum","s",num_bool(attach)),1]),
        row("coverage","constraint","每个需求点至少被一个已连接站覆盖","n",
            ["le",1,bind("sum","si",indicator(["le",at("distance","i","n"),radius],num_bool(attach)))]),
        row("objective","objective","最小化归一化飞行距离与启用站数的加权和","",
            ["add",["mul",["div",weight,at("travelScale")],travel],
             ["mul",["div",["sub",1,weight],at("facilityScale")],sites]]),
    ])


NODE_NUMBER = """def relayNode (p : Parameter) : WholeReference.Node p ≃ Fin (p.hubs+p.stations) := finSumFinEquiv"""

COVER_BALANCE = """
  unfold gradingModel WholeReference.model WholeReference.feasible gold8 gold9 gold10 gold11 gold12
  constructor
  · rintro ⟨a,b,c,h,f⟩
    refine ⟨?_,?_,c,?_,?_⟩
    · intro s i k
      obtain ⟨v,rfl⟩ := (relayNode p).surjective k
      simpa only [Equiv.apply_eq_iff_eq,WholeReference.outgoing,WholeReference.incoming,WholeReference.bit,zero_sub] using a s i v
    · simpa only [Equiv.apply_eq_iff_eq,WholeReference.outgoing,WholeReference.bit] using b
    · simpa only [WholeReference.bit] using h
    · simpa only [WholeReference.bit] using f
  · rintro ⟨a,b,c,h,f⟩
    refine ⟨?_,?_,c,?_,?_⟩
    · intro s i k
      simpa only [Equiv.apply_eq_iff_eq,WholeReference.outgoing,WholeReference.incoming,WholeReference.bit,zero_sub] using a s i (relayNode p k)
    · simpa only [Equiv.apply_eq_iff_eq,WholeReference.outgoing,WholeReference.bit] using b
    · simpa only [WholeReference.bit] using h
    · simpa only [WholeReference.bit] using f
"""

def relay_profile(profile):
    symbols = {key: ([name],axes.split(),"decision" if key in DECISION else "input",sort,getter)
               for key,(name,axes,sort,getter) in FIELDS.items()}
    def point(demands):
        return (f"(⟨0,1,{demands},0⟩ : Parameter)",
                "⟨Fin.elim0,Fin.elim0,Fin.elim0,1,fun _ _ => 0,0,1,1⟩",
                "⟨fun _ => true,fun s _ => Fin.elim0 s,fun s _ _ => Fin.elim0 s⟩")
    return profile(AXES,symbols,relay_rows(),
                   ("WholeReference.model","WholeReference.legal","WholeReference.feasible","WholeReference.objective",
                    "WholeReference.outgoing","WholeReference.incoming","WholeReference.bit","Function.Injective",
                    "Prod.mk.injEq","Equiv.apply_eq_iff_eq","Bool.and_eq_true"),
                   (point(0),point(1)),supporting_lemmas=NODE_NUMBER, cover_proofs={"constraint":COVER_BALANCE})


def relay_sample():
    fields = []
    for key,(name,axes,sort,_) in FIELDS.items():
        declaration = dict(id=key, meaning=name, axes=axes.split(),kind="decision" if key in DECISION else "input",
                           sort=sort.split(":")[0])
        if ":" in sort:
            declaration["target_axis"] = sort.split(":")[1]
        fields.append(declaration)
    return dict(version="formula-meaning-1",sense="min",axes={k:v[0][0] for k,v in AXES.items()},
                symbols=fields,formulas=[dict(id=tag,kind=g,meaning=m[0],expr=deepcopy(expr))
                                        for tag,(g,m,expr) in relay_rows().items()])
