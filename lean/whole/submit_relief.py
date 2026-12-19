"""P0310 single-period relief supplies, source equations (20), (22)–(25)."""


AXES = dict(centers="配送中心", regions="受灾区域", groups="受灾区域组", kinds="物资种类", vehicles="车型")
FIELDS = {
    "member": ("区域属于该组", ["regions","groups"], "prop", "fun i g => d.regionGroup i = g"),
    "demand": ("区域需求量", ["regions","kinds"], "number", "d.demand"),
    "stock": ("中心期初库存", ["centers","kinds"], "number", "d.stock"),
    "volume": ("物资单位体积", ["kinds"], "number", "d.volume"),
    "capacity": ("车型单车容量", ["vehicles"], "number", "d.capacity"),
    "trips": ("本期可用车次", ["centers","vehicles"], "nat", "fun m v => (d.trips m v : ℝ)"),
    "setup": ("单位设置费用系数", ["centers","kinds"], "number", "d.setup"),
    "elapsed": ("距上次物资到达的时间", ["regions"], "number", "d.elapsed"),
    "transit": ("单位运输费用", ["centers","regions","kinds"], "number", "d.transit"),
    "urgency": ("组紧急评价", ["groups"], "number", "d.urgency"),
    "lowCoverage": ("需求满足程度归一化下界", ["groups"], "number", "d.lowCoverage"),
    "highCoverage": ("需求满足程度归一化上界", ["groups"], "number", "d.highCoverage"),
    "lowCost": ("费用归一化下界", ["groups"], "number", "d.lowCost"),
    "highCost": ("费用归一化上界", ["groups"], "number", "d.highCost"),
    "coverageWeight": ("满足权重", [], "number", "d.coverageWeight"),
    "costWeight": ("费用权重", [], "number", "d.costWeight"),
    "shipment": ("配送数量", ["centers","regions","kinds"], "number", "x"),
}


def relief_profile(profile):
    axes = {axis: ([name], "p." + axis) for axis, name in AXES.items()}
    symbols = {key: ([label], order, "decision" if key == "shipment" else "input", sort, getter)
               for key,(label,order,sort,getter) in FIELDS.items()}
    rows = {}
    for kind, entries in [
        ("input", [
            ("demand-domain", "需求非负", "∀ i k, 0 ≤ d.demand i k"),
            ("stock-domain", "库存非负", "∀ m k, 0 ≤ d.stock m k"),
            ("norm-bounds", "归一化上界严格大于下界", "∀ g, d.lowCoverage g < d.highCoverage g ∧ d.lowCost g < d.highCost g"),
            ("coverage-weight", "满足权重非负", "0 ≤ d.coverageWeight"),
            ("cost-weight", "费用权重非负", "0 ≤ d.costWeight"),
            ("unit-weights", "两个权重之和为一", "d.coverageWeight + d.costWeight = 1"),
            ("urgency-sum", "组紧急评价之和非零", "(∑ g, d.urgency g) ≠ 0")]),
        ("constraint", [
            ("shipment-domain", "配送数量非负", "∀ m i k, 0 ≤ x m i k"),
            ("demand", "配送量不得超过区域需求", "∀ i k, (∑ m, x m i k) ≤ d.demand i k"),
            ("stock", "配送量不得超过中心库存", "∀ m k, (∑ i, x m i k) ≤ d.stock m k"),
            ("vehicle", "总配送体积不得超过运力", "∀ m, (∑ i, ∑ k, d.volume k * x m i k) ≤ ∑ v, d.capacity v * d.trips m v")]),
        ("objective", [("objective","紧急权重加权的综合得分","∑ g, WholeReference.groupScore d x g")]),
    ]:
        for tag,label,expr in entries:
            rows[tag] = kind,[label],expr
    witness = ("(⟨1,1,1,1,1⟩ : Parameter)",
               "⟨fun _ => 0,fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,"
               "fun _ _ => 0,fun _ => 1,fun _ _ _ => 0,fun _ => 1,fun _ => 0,fun _ => 1,"
               "fun _ => 0,fun _ => 1,1,0⟩", "fun _ _ _ => 1")
    return profile(axes, symbols, rows, ("WholeReference.model","WholeReference.legal","WholeReference.feasible",
                                        "WholeReference.groupScore"), (witness,))


def relief_sample():
    def at(key, *idx):
        return ["at", key, *idx]
    dimensions = dict(m="centers", i="regions", g="groups", k="kinds", v="vehicles", h="groups")
    def bind(op, indices, body):
        for index in reversed(indices):
            body = [op, index, dimensions[index], body]
        return body
    def total(indices, body):
        return bind("sum", indices, body)
    def every(indices, body):
        return bind("all", indices, body)
    def in_group(body):
        return total("i", ["ifProp", at("member","i","g"), body, 0])

    demand = at("demand","i","k")
    stock = at("stock","m","k")
    shipment = at("shipment","m","i","k")
    coverage = at("coverageWeight")
    cost = at("costWeight")
    min_coverage, max_coverage, min_cost, max_cost = [at(key,"g") for key in
        ("lowCoverage","highCoverage","lowCost","highCost")]
    inputs = [
        ("需求非负",every("ik",["le",0,demand])), ("库存非负",every("mk",["le",0,stock])),
        ("归一化上界严格大于下界",every("g",["and",["lt",min_coverage,max_coverage],["lt",min_cost,max_cost]])),
        ("满足权重非负",["le",0,coverage]), ("费用权重非负",["le",0,cost]), ("两个权重之和为一",["eq",["add",coverage,cost],1]),
        ("组紧急评价之和非零", ["not",["eq",total("g",at("urgency","g")),0]])]
    constraints = [
        ("配送数量非负",every("mik",["le",0,shipment])),
        ("配送量不得超过区域需求",every("ik",["le",total("m",shipment),demand])),
        ("配送量不得超过中心库存",every("mk",["le",total("i",shipment),stock])),
        ("总配送体积不得超过运力",every("m",["le", total("ik",["mul",at("volume","k"),shipment]),
                                      total("v",["mul",at("capacity","v"),at("trips","m","v")])]))]
    group_demand = in_group(total("k",demand))
    filled = ["div",in_group(total("mk",shipment)),group_demand]
    unit_cost = ["add",["mul",at("setup","m","k"),at("elapsed","i")],at("transit","m","i","k")]
    group_cost = in_group(total("mk",["mul",unit_cost,shipment]))
    def weighted(weight, actual, low, high):
        return ["div",["mul",weight,["sub",actual,low]],["sub",high,low]]
    score = ["sub",weighted(coverage,filled,min_coverage,max_coverage),weighted(cost,group_cost,min_cost,max_cost)]
    urgency = ["div",at("urgency","g"),total("h",at("urgency","h"))]
    objective = total("g",["ifProp",["lt",0,group_demand],["mul",urgency,score],0])
    formulas = []
    for kind, group in (("input",inputs),("constraint",constraints),("objective",[("紧急权重加权的综合得分",objective)])):
        for label,expr in group:
            formulas.append(dict(id=f"r{len(formulas)}",meaning=label,kind=kind,expr=expr))
    return dict(version="formula-meaning-1",sense="max",axes=AXES.copy(),
                symbols=[dict(id=k,meaning=label,axes=order,sort=sort,kind="decision" if k=="shipment" else "input")
                         for k,(label,order,sort,_) in FIELDS.items()],formulas=formulas)
