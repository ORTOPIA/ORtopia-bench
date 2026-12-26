"""Field-aware candidate generation. Lean validates the input, one lift, and absence of every opposing lift."""

import re
from . import focused
from pathlib import Path
from whole import basis


def strip(t):
    t = t.strip()
    while t.startswith("(") and t.endswith(")"):
        n = 0
        for i, c in enumerate(t):
            n += (c == "(") - (c == ")")
            if not n:
                break
        if i < len(t) - 1:
            break
        t = t[1:-1].strip()
    return t


def arrows(t):
    a = []
    t = strip(t)
    n = 0
    for j, c in enumerate(t):
        n += (c in "([{⟨") - (c in ")]}⟩")
        if n == 0 and c == "→":
            return [t[:j].strip(), *arrows(t[j + 1 :])]
    return [t]


def fields(s, name):
    a = re.search(r"(?m)^structure " + name + r"\b[^\n]*where\s*\n((?:[ \t]+[^\n]*\n|\n)+)", s)
    if not a:
        return []
    return [(n, ty.strip()) for n, ty in re.findall(r"(?m)^  ([\w₁₂₃]+)\s*:\s*([^\n]+)", a[1])]


def scalar(k, key, ty, kind, seed):
    bits = arrows(ty)
    n = len(bits) - 1
    key = key.lower()
    plain = strip(bits[-1])
    lo = bool(
        re.search(
            "initial|fixed|origin|start|low|min|prior|prev|lost|risk|earli|excess|intermediate|release|slack|predecess|extra|demand|before|cost|depot|discounted|spent|base|pred|intercept|current|begin|off|unload|chargecost|tolerance|slope|loss|variance|rho|sigma|diagonal|offset",
            key,
        )
    )
    hi = bool(
        re.search(
            "destination|due|end|late|upper|cap|availability|ready|max|length|deadline|horizon|latest|bound|volume|time|bigm|supply|budget|high|price|terminal|limit|reward",
            key,
        )
    )
    if kind == "dimension":
        num = "1" if not re.search("extra|preceding|pred|intermediate|past|before", key) else "0"
        if seed == 2 and not lo and not re.search("scenario|world|case|outcome|sample|shock", key):
            num = "2"
        if seed == 3 and re.search(
            "optional|inactive|extra|stocks|generator|customers|storage|preceding|releases|orders|excess|tickets|chargers|parcels|stops|vehicles|reserves|plants|jobs|trucks|lines",
            key,
        ):
            num = "0"
    elif kind == "plan":
        num = str(seed % 2)
    else:
        num = "1" if seed == 1 else "2" if hi else "0" if lo else "1"
        if any(k in key for k in ("prob", "weight", "fraction", "distribution")):
            num = "1"
        if k == "P0503" and key == "weight":
            num = "8"
        if key in ["bigm", "large", "infinity"]:
            num = "8"
        if seed == 3 and not hi and not lo and kind == "input":
            num = "0"
    if plain == "Type":
        v = "Unit"
    elif plain.startswith("MeasurableSpace "):
        v = "⊤"
    elif plain in ["Bool", "Prop"]:
        b = kind == "input" and any(
            a in key
            for a in (
                "valid",
                "exist",
                "allowed",
                "active",
                "heavy",
                "needs",
                "available",
                "supply",
                "reached",
                "admissible",
                "eligible",
                "possible",
                "mandatory",
            )
        )
        if seed == 3 and kind == "input":
            b = not b
        if kind == "plan":
            b = seed == 1
        v = ("true" if b else "false") if plain == "Bool" else ("True" if b else "False")
    elif plain.startswith("Option "):
        v = "none"
    elif plain.startswith("List "):
        v = "[]"
    elif plain.startswith(("Finset ", "Set ")):
        v = "∅"
    elif plain in ["ℕ", "Nat", "Int", "ℤ", "ℝ", "Real", "ℚ", "ℝ≥0∞", "ℝ≥0", "Rat"]:
        v = num
    elif plain.startswith(("MeasureTheory.Measure ", "Measure ")):
        v = "(by first | exact MeasureTheory.Measure.dirac () | exact 0)"
    else:
        v = "(by first | exact 0 | exact () | exact default | exact 1 | exact false | exact none | infer_instance | exact Fin.elim0 (by assumption))"
    return ("fun " + "_ " * n + "=> " if n else "") + v


def record(k, s, name, kind, seed):
    if kind == "dimension":
        if k in (
            "P0092",
            "P0440",
            "P0456",
            "P0465",
            "P0472",
            "P0474",
            "P0489",
            "P0496",
            "P0529",
        ):
            return "()"
        if k == "P0471":
            return "true" if seed % 2 else "false"
        if k in ("P0462", "P0409", "P0177", "P0466"):
            return "1"
    if kind == "input" and k == "P0496":
        return "0"
    fs = fields(s, name)
    if fs:
        return (
            "⟨"
            + ", ".join(
                focused.preset(
                    k,
                    n,
                    t,
                    kind,
                    seed,
                    scalar(k, n, t, kind, 1 if seed >= 2 and k in focused.options else seed),
                )
                for n, t in fs
            )
            + "⟩"
        )
    return fallback(seed)


def fallback(seed):
    a = (
        "first | exact "
        + str(seed % 2)
        + " | exact () | exact false | exact none | exact default | exact 0 | exact 1 | exact Unit | exact ⊤"
    )
    l = (
        a
        + " | (intros; solve | exact "
        + str(seed % 2)
        + " | exact 0 | exact () | exact false | exact none)"
    )
    return "(by " + l + " | (constructor <;> (" + l + ")))"


def defs(k):
    d = basis.rows.problem_dirs()[k] / "lean"
    s = "\n".join(
        f.read_text(encoding="utf-8-sig")
        for f in [
            d / "WholeReference.lean",
            d / "SelectedModel.lean",
            d / "AllocationVariants.lean",
        ]
        if f.exists()
    )
    return re.sub(r"--[^\n]+", "", s)


def test(k, s, seed, rule, *, record=record):
    param = record(k, s, "Parameter", "dimension", seed)
    inp = record(k, s, "Input", "input", seed)
    pn = "Plan" if fields(s, "Plan") else "Decision"
    plan = record(k, s, pn, "plan", seed)
    mod = "AllocationVariants.model" if k == "P0462" else "WholeReference.model"
    aux = [
        "WholeReference." + n
        for n in ("legal", "accepts", "validInput", "valid", "feasible", "rows", "bit")
        if re.search(r"(?m)^def " + n + r"\b", s.split("end WholeReference")[0])
    ]
    expr = "gold, submitted, " + mod + (", " + ", ".join(aux) if aux else "")
    if k in ("P0160", "P0189"):
        expr += ", WholeReference.depot, WholeReference.terminal"
    norm = "Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.ext_iff, Fin.val_succ, Function.Injective"
    input_thm = f"""namespace Test{seed}
def trial : Option (Σ p : GParam, {{d : GInput p // (gold p).accepts d}}) := by
  first
  | ortopia_try 200000 =>
    let m : GParam := {param}
    let a : GInput m := {inp}
    refine some ⟨m,a,?_⟩
    first
    | decide
    | norm_num [m,a,{expr},{norm}] <;> first | omega | simp | decide
    | simp [m,a,{expr},{norm}] <;> try decide
  | exact none
"""
    logic = ""
    for side, other, refute in [
        ("gold", "submitted", "refOnly"),
        ("submitted", "gold", "candOnly"),
    ]:
        for attempt in [plan, fallback(seed + 1)]:
            logic += f"""  | ortopia_try 190000 =>
    apply Pilot.Finding.different
    intro eqv
    let z := trial.get (by rfl)
    let p := z.1
    let a := z.2.val
    let x : ({side} p).Raw a := {attempt}
    refine PlanGraph.{refute} (a:=gold p) (b:=submitted p) a x z.2.property ?_ ?_ (eqv p)
    · norm_num [x,a,z,p,trial,Option.get,{expr},{norm}] <;> first | decide | omega | simp
    · rintro ⟨y,hy,hp,hv⟩
      try dsimp only [{expr}] at hp hv
      try subst y
      first
      | contradiction
      | norm_num [x,a,z,p,trial,Option.get,{expr},{norm}] at hy hv hp <;> try linarith
      | norm_num [x,a,z,p,trial,Option.get,{expr},{norm}] at hy hv <;> try linarith
"""
    return (
        input_thm
        + """def separate : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
"""
        + logic
        + f"""  | exact .unknown
end Test{seed}
#print axioms Test{seed}.trial
#print axioms Test{seed}.separate
#reduce Test{seed}.trial.isSome
#reduce Test{seed}.separate.status
"""
    )
