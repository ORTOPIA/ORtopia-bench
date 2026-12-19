"""P0111 display menus with independent driver choices and capacity bounds."""


def menu_profile(profile):
    axes = {"driver": (["司机", "空闲司机"], "p.drivers"), "order": (["订单", "未匹配订单"], "p.orders")}
    symbols = {
        "limit": (["展示司机上限"], [], "input", "nat", "(d.maxExposure : ℝ)"),
        "maxMenu": (["菜单大小上限"], [], "input", "nat", "(d.maxMenu : ℝ)"),
        "utility": (["订单吸引力"], ["driver", "order"], "input", "number", "d.attractiveness"),
        "decline": (["拒单吸引力"], ["driver"], "input", "number", "d.decline"),
        "display": (["展示记录", "菜单展示记录"], ["driver", "order"], "decision", "bool", "x"),
    }
    rows = {
        "drivers": ("input", ["司机集合非空"], "0 < p.drivers"),
        "orders": ("input", ["订单集合非空"], "0 < p.orders"),
        "menu-positive": ("input", ["菜单大小上限为正"], "0 < d.maxMenu"),
        "limit-positive": ("input", ["展示司机上限为正"], "0 < d.maxExposure"),
        "decline-positive": ("input", ["拒单吸引力为正"], "∀ i, 0 < d.decline i"),
        "utility-nonnegative": ("input", ["订单吸引力非负"], "∀ i j, 0 ≤ d.attractiveness i j"),
        "exposure-cap": ("constraint", ["订单展示司机数量上限"],
                         "∀ j, (∑ i, if x i j then 1 else 0 : Nat) ≤ min d.maxExposure p.drivers"),
        "menu-cap": ("constraint", ["司机菜单大小限制"],
                     "∀ i, (∑ j, if x i j then 1 else 0 : Nat) ≤ min d.maxMenu p.orders"),
        "objective": ("objective", ["期望匹配订单数"], "∑ j, (1 - ∏ i, (1 - selectionProbability d x i j))"),
    }
    count_cast = """theorem menuCountCast {n : Nat} (f : Fin n → Bool) (bound population : Nat) :
    ((∑ i, if f i then 1 else 0 : Nat) ≤ min bound population) ↔
    ((∑ i, if f i then 1 else 0 : ℝ) ≤ min (bound : ℝ) (population : ℝ)) := by
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_min, Nat.cast_one, Nat.cast_zero]
"""
    return profile(axes, symbols, rows, ("WholeReference.model", "WholeReference.displayedUtility",
                   "WholeReference.selectionProbability", "menuCountCast", "Nat.cast_pos"),
                   (("(⟨1,1⟩ : Parameter)", "⟨1,1,fun _ _ => 1,fun _ => 1⟩", "fun _ _ => true"),),
                   supporting_lemmas=count_cast)


def menu_sample():
    """Independent model submission using local role names and a transposed utility table."""
    def at(s, *idx):
        return ["at", s, *idx]
    def bit(i, j, value=1):
        return ["if", ["eq", at("show", i, j), ["bool", True]], value, 0]
    symbols = [
        ("maxA", "展示司机上限", [], "input", "nat"), ("maxB", "菜单大小上限", [], "input", "nat"),
        ("u", "订单吸引力", ["O","D"], "input", "number"), ("skip", "拒单吸引力", ["D"], "input", "number"),
        ("show", "展示记录", ["D","O"], "decision", "bool"),
    ]
    rows = [
        ("司机集合非空", ["gt", ["size","D"], 0]), ("订单集合非空", ["gt", ["size","O"], 0]),
        ("菜单大小上限为正", ["gt",at("maxB"),0]), ("展示司机上限为正", ["gt",at("maxA"),0]),
        ("拒单吸引力为正", ["all","i","D",["lt",0,at("skip","i")]]),
        ("订单吸引力非负", ["all","i","D",["all","j","O",["le",0,at("u","j","i")]]]),
        ("订单展示司机数量上限",["all","j","O",["le",["sum","i","D",bit("i","j")],["min",at("maxA"),["size","D"]]]]),
        ("司机菜单大小限制",["all","i","D",["le",["sum","j","O",bit("i","j")],["min",at("maxB"),["size","O"]]]]),
    ]
    denominator = ["add", at("skip","i"), ["sum","k","O",bit("i","k",at("u","k","i"))]]
    probability = ["div",bit("i","j",at("u","j","i")),denominator]
    rows.append(("期望匹配订单数",["sum","j","O",["sub",1,["prod","i","D",["sub",1,probability]]]]))
    return dict(version="formula-meaning-1",sense="max",axes={"O":"订单","D":"司机"},
                symbols=[dict(id=k,meaning=m,axes=a,kind=g,sort=t) for k,m,a,g,t in symbols],
                formulas=[dict(id=f"m{i}",meaning=m,expr=expr,
                               kind="input" if i < 6 else "constraint" if i < 8 else "objective")
                          for i,(m,expr) in enumerate(rows)])
