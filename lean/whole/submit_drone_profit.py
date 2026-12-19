"""Finite-deadline drone network. The published plan is continuous, including the idle plan."""
from copy import deepcopy

FIELDS = {
    "demandScale": ("需求系数", "input"), "margin": ("单位商品边际收益", "input"),
    "speedCost": ("距离配送费用中的速度平方系数", "input"), "networkCost": ("网络经营费用系数", "input"),
    "centers": ("配送中心规模", "decision"), "speed": ("无人机角速度", "decision"),
    "arc": ("每个中心单侧服务圆弧长度", "decision"),
}
AXES = {"bands": (["时限分区", "配送时限分区"], "p")}


def multiply(*terms):
    head, *tail = terms
    for factor in tail:
        head = ["mul", head, factor]
    return head


def formulas():
    scale, margin, speed_cost, fixed_cost, centers, speed, arc = (["at", k] for k in FIELDS)
    m = ["size", "bands"]
    ordinal_root = ["sqrt", ["add", ["indexValue", "i"], 1]]
    root_sum = ["sum", "i", "bands", ordinal_root]
    inv_sum = ["sum", "i", "bands", ["div", 1, ordinal_root]]
    two = ["rat", 2, 1]
    income = multiply(two, centers, scale, margin, inv_sum, ["sqrt", ["div", multiply(arc, speed), m]])
    speed_power = multiply(["powNat", speed, 5], ["powNat", arc, 3])
    cost = multiply(two, centers, scale, speed_cost, ["sqrt", ["div", speed_power, ["powNat", m, 3]]],
                    ["sub", multiply(two, root_sum), inv_sum])
    value = ["sub", ["sub", income, cost], multiply(fixed_cost, ["powNat", centers, 2])]
    return {
        "positiveBands": ("input", ["时限分区数严格为正"], ["lt", 0, m]),
        "positiveDemand": ("input", ["需求系数严格为正"], ["lt", 0, scale]),
        "marginDomain": ("input", ["单位商品边际收益非负"], ["le", 0, margin]),
        "speedCostDomain": ("input", ["速度平方费用系数非负"], ["le", 0, speed_cost]),
        "networkDomain": ("input", ["网络经营费用系数非负"], ["le", 0, fixed_cost]),
        "centersDomain": ("constraint", ["配送中心规模非负"], ["le", 0, centers]),
        "speedDomain": ("constraint", ["角速度非负"], ["le", 0, speed]),
        "arcDomain": ("constraint", ["单侧服务圆弧长度非负"], ["le", 0, arc]),
        "coverage": ("constraint", ["各中心覆盖不能超过整个圆周"], ["le", multiply(centers, arc), ["pi"]]),
        "objective": ("objective", ["扣除配送费用和网络费用的经营利润"], value),
    }


def drone_profile(profile):
    symbols = {key: ([label], [], kind, "number", ("d." if kind=="input" else "x.") + key)
               for key, (label, kind) in FIELDS.items()}
    points = (("1", "(⟨1,1,0,1⟩ : Data)", "(⟨0,0,0⟩ : Decision)"),
              ("1", "(⟨1,1,0,1⟩ : Data)", "(⟨1,0,0⟩ : Decision)"))
    return profile(AXES, symbols, formulas(), ("WholeReference.model", "WholeReference.profit"),
                   points, row_simp=("Real.pi_nonneg",), witness_simp=("WholeReference.model",
                   "WholeReference.profit", "Real.pi_nonneg", "Real.sqrt_zero", "Real.sqrt_one"))


def drone_sample():
    return dict(version="formula-meaning-1", sense="max", axes={"bands":"时限分区"},
                symbols=[dict(id=k, meaning=t, axes=[], kind=g, sort="number") for k,(t,g) in FIELDS.items()],
                formulas=[dict(id="f"+str(i), kind=kind, meaning=label[0], expr=deepcopy(tree))
                          for i,(kind,label,tree) in enumerate(formulas().values())])
