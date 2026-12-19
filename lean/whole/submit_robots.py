"""P0347 assign each parcel to a truck or a robot in its home zone."""
AXES = dict(parcels="包裹", zones="区域", robots="区域内可用机器人")
FIELDS = {
    "home": ("包裹所属区域", ["parcels","zones"], "prop", "fun i z => d.home i = z"),
    "weight": ("包裹重量", ["parcels"], "number", "d.weight"), "size": ("包裹尺寸", ["parcels"], "number", "d.size"),
    "weightLimit": ("重量门槛", [], "number", "d.weightLimit"), "sizeLimit": ("尺寸门槛", [], "number", "d.sizeLimit"),
    "distance": ("包裹对距离", ["parcels","parcels"], "number", "d.distance"),
    "distanceLimit": ("距离门槛", [], "number", "d.distanceLimit"),
    "truckCapacity": ("卡车容量", [], "number", "d.truckCapacity"),
    "robotCapacity": ("机器人件数容量", [], "number", "d.robotCapacity"),
    "truckUnit": ("卡车单件费用", [], "number", "d.truckUnit"), "robotUnit": ("机器人单件费用", [], "number", "d.robotUnit"),
    "truckFixed": ("卡车固定费用", [], "number", "d.truckFixed"), "robotFixed": ("机器人固定费用", [], "number", "d.robotFixed"),
    "truck": ("卡车直送状态", ["parcels"], "bool", "x.truck"), "deliver": ("机器人配送状态", ["parcels","zones","robots"], "bool", "x.deliver"),
    "enabled": ("机器人启用状态", ["zones","robots"], "bool", "x.enabled"), "trucks": ("卡车数量", [], "nat", "(x.trucks : ℝ)"),
}
DECISIONS = {"truck","deliver","enabled","trucks"}


def robot_profile(profile):
    axes = {key: ([label], "p." + key) for key,label in AXES.items()}
    axes["robots"] = ([AXES["robots"]], "p.robots", "zones")
    fields = {k: ([label], order, "decision" if k in DECISIONS else "input", sort, getter)
              for k,(label,order,sort,getter) in FIELDS.items()}
    entries = [
        ("fleet-min", "至少一辆卡车","(1 : ℝ) ≤ (x.trucks : ℝ)"),
        ("assignment", "每件包裹恰好分配一次",
         "∀ i z, d.home i = z → bit (x.truck i) + (∑ r, bit (x.deliver i z r)) = 1"),
        ("oversize", "超限包裹必须由卡车直送",
         "∀ i, d.weight i > d.weightLimit ∨ d.size i > d.sizeLimit → x.truck i = true"),
        ("zone", "不允许跨区配送", "∀ i z r, z ≠ d.home i → x.deliver i z r = false"),
        ("robot-load", "机器人承件量不超过启用容量",
         "∀ z r, (∑ i, if d.home i = z then bit (x.deliver i z r) else 0) ≤ d.robotCapacity * bit (x.enabled z r)"),
        ("truck-load", "直送包裹与补给机器人合计不得超过卡车容量",
         "(∑ i, bit (x.truck i)) + (∑ z, ∑ r, bit (x.enabled z r)) ≤ d.truckCapacity * x.trucks"),
        ("separation", "距离超限的包裹不能由同一机器人配送",
         "∀ z r i j, d.distance i j > d.distanceLimit → bit (x.deliver i z r) + bit (x.deliver j z r) ≤ 1"),
    ]
    rows = {k: ("constraint", [m], expr) for k,m,expr in entries}
    rows["objective"] = ("objective", ["配送和启用总费用"], "WholeReference.cost d x")
    home = """theorem nativeHome {p : Parameter} (d : Input p) (x : Plan p) :
    (∀ i z, d.home i = z → bit (x.truck i) + (∑ r, bit (x.deliver i z r)) = 1) ↔
    (∀ i, bit (x.truck i) + (∑ r, bit (x.deliver i (d.home i) r)) = 1) := by
  constructor
  · intro h i; exact h i _ rfl
  · intro h i z hz; subst z; exact h i
"""
    point = ("(⟨1,1,fun _ => 1⟩ : Parameter)", "⟨fun _ => 0,fun _ => 1,fun _ => 1,1,1,fun _ _ => 0,1,1,1,1,1,1,1⟩",
             "⟨fun _ => true,fun _ _ _ => false,fun _ _ => false,1⟩")
    return profile(axes, fields, rows, ("WholeReference.model","WholeReference.feasible","WholeReference.cost",
                   "nativeHome","Nat.one_le_cast","WholeReference.bit","ne_comm"), (point,), supporting_lemmas=home)


def robot_sample():
    def at(*args): return ["at",*args]
    def b(term): return ["if",["eq",term,["bool",True]],1,0]
    def bind(op, indexes, term):
        for i in reversed(indexes):
            if i == "r":
                term = [op + "In",i,"robots","z",term]
            else:
                term = [op,i,"zones" if i == "z" else "parcels",term]
        return term
    direct = at("truck","i")
    deliver = at("deliver","i","z","r")
    robot = at("enabled","z","r")
    home = at("home","i","z")
    trucks = at("trucks")
    fleet = bind("sum","zr",b(robot))
    truck_jobs = bind("sum","i",b(direct))
    rows = [
        ("至少一辆卡车",["le",1,trucks]),
        ("每件包裹恰好分配一次",bind("all","iz",["implies",home,["eq",["add",b(direct),bind("sum","r",b(deliver))],1]])),
        ("超限包裹必须由卡车直送",bind("all","i",["implies",
            ["or",["gt",at("weight","i"),at("weightLimit")],["gt",at("size","i"),at("sizeLimit")]],["eq",direct,["bool",True]]])),
        ("不允许跨区配送",bind("all","izr",["implies",["not",home],["eq",deliver,["bool",False]]])),
        ("机器人承件量不超过启用容量",bind("all","zr",["le",bind("sum","i",["ifProp",home,b(deliver),0]),["mul",at("robotCapacity"),b(robot)]])),
        ("直送包裹与补给机器人合计不得超过卡车容量",["le",["add",truck_jobs,fleet],["mul",at("truckCapacity"),trucks]]),
        ("距离超限的包裹不能由同一机器人配送",bind("all","zrij",["implies",["gt",at("distance","i","j"),at("distanceLimit")],
                                  ["le",["add",b(deliver),b(at("deliver","j","z","r"))],1]])),
    ]
    terms = [["mul",at("truckUnit"),truck_jobs], ["mul",at("robotUnit"),bind("sum","izr",b(deliver))],
             ["mul",at("truckFixed"),trucks], ["mul",["add",at("robotFixed"),at("truckUnit")],fleet]]
    total = terms[0]
    for term in terms[1:]:
        total = ["add",total,term]
    rows.append(("配送和启用总费用",total))
    return dict(version="formula-meaning-1",sense="min",axes=AXES.copy(),
                symbols=[dict(id=k,meaning=label,axes=order,sort=sort,kind="decision" if k in DECISIONS else "input")
                         for k,(label,order,sort,_) in FIELDS.items()],
                formulas=[dict(id=f"r{i}",meaning=m,kind="objective" if i==len(rows)-1 else "constraint",expr=expr)
                          for i,(m,expr) in enumerate(rows)])
