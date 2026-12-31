"""Closed participant AST for a model on the public input, plan and value types.

Only structure projections, type constructors and mathematical operations can be
referenced. No participant text is parsed as Lean. Dependent types and the final
dimensions are checked by elaborating the resulting term at the expected type.
"""

import re
import unicodedata
from pathlib import Path

from . import basis, meanings, observation


class Invalid(ValueError):
    """Malformed AST or invalid declaration."""


class Unaligned(Invalid):
    """The public field intended by a participant needs clarification."""

    def __init__(self, message, local_key=None):
        super().__init__(message)
        self.local_key = local_key


IDENT = r"[^\W\d][\w']*"
IDENT_PATH = rf"{IDENT}(?:\.{IDENT})*"
DECL = re.compile(rf"^(structure|inductive|abbrev)\s+({IDENT_PATH})(.*)")


def _no_comments(text):
    # Lean block comments can nest; retain line starts used by the declaration scanner.
    out = []
    depth = 0
    offset = 0
    token = re.compile(r"/-|-\/|--")
    while match := token.search(text, offset):
        fragment = text[offset : match.start()]
        out.append("\n" * fragment.count("\n") if depth else fragment)
        offset = match.end()
        if match[0] == "/-":
            depth += 1
            out.append(" ")
        elif match[0] == "-/" and depth:
            depth -= 1
        elif match[0] == "--" and not depth:
            offset = text.find("\n", offset)
            if offset < 0:
                return "".join(out)
    if not depth:
        out.append(text[offset:])
    return "".join(out)


def _declarations(path, result):
    lines = _no_comments(path.read_text(encoding="utf-8-sig")).splitlines()
    ns = []
    owner = None
    previous_fields = []
    for line in lines:
        if not line.strip():
            continue
        if owner and owner[1] == "inductive" and line.lstrip().startswith("|"):
            _constructors(result, owner[0], line)
            continue
        if not line[0].isspace():
            owner = None
            previous_fields = []
            if match := re.fullmatch(rf"namespace\s+({IDENT_PATH})\s*", line):
                ns.append(match[1])
            elif re.match(r"^(?:noncomputable\s+)?section\b", line):
                ns.append(None)
            elif re.match(r"^end(?:\s|$)", line):
                if ns:
                    ns.pop()
            elif match := DECL.match(line):
                kind, name, tail = match.groups()
                full = ".".join([*(n for n in ns if n), name])
                # Only type/coordinate information is public. Definitions of gold
                # predicates, value functions, witnesses and theorems are skipped.
                if kind == "abbrev":
                    if (
                        full == result["roots"]["plan"].split()[0]
                        and re.fullmatch(r"\s*:\s*(?:Parameter|Bool)\s*→\s*Type\s*", tail)
                    ):
                        # A dependent plan can be declared by equations instead of :=.
                        # Parse only a closed list of record names, never equation bodies.
                        result["_bool_plan"] = {}
                        owner = (full, "bool_plan")
                        continue
                    if ":=" in tail and name[0].isupper() and "." not in name:
                        result["type_notation"][full] = tail.strip()
                        owner = (full, kind)
                    continue
                owner = (full, kind)
                result["structures" if kind == "structure" else "variants"][full] = {
                    "signature": tail.strip(),
                    "members": [],
                }
                if kind == "inductive":
                    _constructors(result, full, tail)
                if kind == "structure" and (m := re.search(rf"\bextends\s+({IDENT_PATH})", tail)):
                    field = "to" + m[1].split(".")[-1]
                    _field(result, full, field, m[1], inherited=True)
        elif owner and owner[1] == "bool_plan":
            branch = re.fullmatch(
                rf"\s*\|\s*(true|false)\s*=>\s*({IDENT_PATH}(?:\s*×\s*{IDENT_PATH})*)\s*",
                line,
            )
            cases = result["_bool_plan"]
            if not branch or branch[1] in cases:
                # Do not infer a partial layout from an unrecognized declaration.
                result.pop("_bool_plan")
                owner = None
                continue
            namespace = owner[0].rsplit(".", 1)[0]
            cases[branch[1]] = [
                name if "." in name else namespace + "." + name
                for name in re.split(r"\s*×\s*", branch[2])
            ]
        elif owner and owner[1] == "abbrev":
            result["type_notation"][owner[0]] += " " + line.strip()
        elif owner and len(line) - len(line.lstrip()) == 2:
            full, kind = owner
            declaration = line.strip()
            if kind == "structure":
                previous_fields = []
                m = re.match(rf"^((?:{IDENT}\s+)*{IDENT})\s*:\s*(.*)$", declaration)
                if m:
                    for field in m[1].split():
                        _field(result, full, field, m[2])
                        previous_fields.append(full + "." + field)
        elif owner and owner[1] == "structure" and previous_fields:
            for key in previous_fields:
                result["fields"][key]["type"] += " " + line.strip()


def _constructors(result, full, text):
    for part in text.split("|")[1:]:
        if m := re.match(rf"\s*({IDENT})(?=\s|:|$)(.*)", part):
            ctor = full + "." + m[1]
            result["variants"][full]["members"].append(ctor)
            result["constructors"][ctor] = {
                "type": full,
                "signature": m[2].split("deriving")[0].strip(),
            }


def _field(result, full, field, typ, inherited=False):
    key = full + "." + field
    result["structures"][full]["members"].append(key)
    aliases = [field, re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", field).replace("_", " ").lower()]
    result["fields"][key] = {
        "owner": full,
        "name": field,
        "type": typ.strip(),
        "aliases": list(dict.fromkeys(aliases)),
        "parent": inherited,
    }


def _public_shapes(result):
    """Keep only the dependency closure of public data types and optional pilot decisions."""
    types = {**result["structures"], **result["variants"], **result["type_notation"]}
    by_name = {}
    for name in types:
        by_name.setdefault(name.rsplit(".", 1)[-1], []).append(name)
    visited = set()
    queue = []

    def dependencies(text, namespace=""):
        for word in re.findall(IDENT_PATH, text):
            if word in types:
                queue.append(word)
            elif namespace + "." + word in types:
                queue.append(namespace + "." + word)
            elif len(by_name.get(word, [])) == 1:
                queue.append(by_name[word][0])

    for root in result["roots"].values():
        dependencies(root)
    cases = result.pop("_bool_plan", {})
    if (
        set(cases) == {"true", "false"}
        and result["type_notation"].get(result["roots"]["parameter"]) == ":= Bool"
        and all(record in result["structures"] for records in cases.values() for record in records)
    ):
        for records in cases.values():
            queue.extend(records)
        result["plan_cases"] = cases
    if "Contract.Decision" in types:
        queue.append("Contract.Decision")
    while queue:
        name = queue.pop()
        if name in visited:
            continue
        visited.add(name)
        decl = types[name]
        namespace = name.rsplit(".", 1)[0]
        if isinstance(decl, str):
            dependencies(decl, namespace)
        else:
            dependencies(decl["signature"], namespace)
            for member in decl["members"]:
                if member in result["fields"]:
                    dependencies(result["fields"][member]["type"], namespace)
                else:
                    dependencies(result["constructors"][member]["signature"], namespace)
    for group in ("structures", "variants", "type_notation"):
        result[group] = {k: v for k, v in result[group].items() if k in visited}
    result["fields"] = {k: v for k, v in result["fields"].items() if v["owner"] in visited}
    result["constructors"] = {
        k: v for k, v in result["constructors"].items() if v["type"] in visited
    }


def _field_aliases(pid, fields):
    # Copy descriptions only for simple accessors that name a unique projection.
    # A derived profile expression is not a record field.
    from .submit_profiles import PROFILES

    if pid not in PROFILES:
        return
    for aliases, _, _, _, accessor in PROFILES[pid].symbols.values():
        m = re.fullmatch(rf"[pdx]\.({IDENT})", accessor)
        if m:
            matches = [v for v in fields.values() if v["name"] == m[1]]
            if len(matches) == 1:
                matches[0]["aliases"] = list(dict.fromkeys([*matches[0]["aliases"], *aliases]))


# Encoding conventions supplement existing field labels without changing their bindings.
INPUT_CONVENTIONS = {
    "P0027": (
        "hubAllowed marks directed hub links that may open. arcAllowed marks existing ordinary "
        "directed arcs. Both tables index the origin first and the destination second. "
        "All entries true, including the diagonal, denotes the original complete network. "
        "fixed marks mandatory links only. Both pathHub and fixed must refer only to permitted "
        "links. Opening and use flags must be false for absent links and arcs. Costs do not "
        "determine availability."
    ),
    "P0518": (
        "Hist may pair the visible history with an independent private draw for the current "
        "period. Before prices are posted, openingInfo supplies the current context, past "
        "feedback and that draw. All products share one draw per period to allow jointly "
        "randomized prices. menu returns a complete admissible price menu for each augmented "
        "history. Deterministic policies may ignore the draw. expect integrates both private "
        "and market randomness under the joint law induced by the menu. Given the same visible "
        "history, the conditional distribution of prices must be the same across true environments. "
        "The shared probability model specifies independence and measurability."
    ),
}


def contract(pid, folder):
    """Expose coordinate declarations only, including imported public record shapes."""
    if basis.pilot.has_reference(pid):
        paths = [
            basis.LEAN / "evaluation/Pilot.lean",
            basis.LEAN / "evaluation" / pid / "Contract.lean",
        ]
        roots = {
            "parameter": "Contract.Parameter",
            "input": "Contract.Data p",
            "plan": "Contract.Plan p",
            "value": "p.num.R",
        }
    elif pid == "P0462":
        paths = [folder / "lean/AllocationVariants.lean"]
        roots = {
            "parameter": "Nat",
            "input": "AllocationVariants.Input p",
            "plan": "AllocationVariants.Plan p",
            "value": "ℝ",
        }
    else:
        file = folder / "lean/WholeReference.lean"
        paths = [folder / "lean" / dep for dep in basis.reference_modules(file)]
        if "import ArchiveReference" in file.read_text(encoding="utf-8"):
            paths.append(basis.LEAN / "lean_model_audit_20/proofs" / (pid + ".lean"))
        paths.append(file)
        roots = {
            "parameter": "WholeReference.Parameter",
            "input": "WholeReference.Input p",
            "plan": "WholeReference.Plan p",
            "value": "WholeReference.Value p",
        }
    result = {
        "problem": pid,
        "version": "whole-model-1",
        "roots": roots,
        "fields": {},
        "structures": {},
        "variants": {},
        "constructors": {},
        "type_notation": {},
    }
    for path in paths:
        _declarations(path, result)
    _public_shapes(result)
    _field_aliases(pid, result["fields"])
    result["observation"] = observation.describe(pid, result, folder)
    meanings.annotate(pid, result["fields"])
    # Publish only participant-facing coordinate conventions, never proof artifacts.
    from unified import counter41
    if pid in counter41.FIELDS:
        result["optional_mathematical_rows"] = {k: list(v) for k, v in counter41.FIELDS[pid].items()}
    encoding = INPUT_CONVENTIONS.get(pid)
    if encoding:
        result["input_conventions"] = encoding
    return result


ROOTS = {"parameter": "p", "input": "d", "raw": "x"}
BASIC_TYPES = {
    "Nat": "Nat",
    "Int": "Int",
    "Rat": "ℚ",
    "Real": "ℝ",
    "Complex": "Complex",
    "NNReal": "NNReal",
    "EReal": "EReal",
    "ENNReal": "ENNReal",
    "Bool": "Bool",
    "Prop": "Prop",
    "Unit": "Unit",
    "Parameter": "GParam",
    "Input": "GInput p",
    "Plan": "GPlan p",
    "Value": "GValue p",
}
INFIX = {
    "add": "+",
    "sub": "-",
    "mul": "*",
    "eq": "=",
    "ne": "≠",
    "lt": "<",
    "le": "≤",
    "gt": ">",
    "ge": "≥",
    "iff": "↔",
    "implies": "→",
    "and": "∧",
    "or": "∨",
    "mem": "∈",
    "subset": "⊆",
    "union": "∪",
    "inter": "∩",
    "cons": "::",
    "append": "++",
    "boolAnd": "&&",
    "boolOr": "||",
    "beq": "==",
}
UNARY = {
    "neg": "-",
    "not": "¬",
    "abs": "abs",
    "fst": "Prod.fst",
    "snd": "Prod.snd",
    "finVal": "Fin.val",
    "finSucc": "Fin.succ",
    "castSucc": "Fin.castSucc",
    "card": "Finset.card",
    "length": "List.length",
    "lastFin": "Fin.last",
    "unwrapSubtype": "Subtype.val",
    "boolNot": "Bool.not",
    "nodup": "List.Nodup",
    "someValue": "Option.some",
    "natSucc": "Nat.succ",
    "natPred": "Nat.pred",
    "listSum": "List.sum",
    "listToFinset": "List.toFinset",
    "listToMultiset": "Multiset.ofList",
    "range": "Set.range",
    "finsetRange": "Finset.range",
    "listRange": "List.range",
    "sSup": "sSup",
    "sInf": "sInf",
    "tsum": "tsum",
    "absurdEmpty": "IsEmpty",
    "finZeroElim": "Fin.elim0",
    "sqrtTotal": "Real.sqrt",
    "sqrtAbs": "Real.sqrt",
    "exp": "Real.exp",
    "log": "Real.log",
    "sin": "Real.sin",
    "cos": "Real.cos",
    "complexRe": "Complex.re",
    "complexIm": "Complex.im",
    "realToNNReal": "Real.toNNReal",
    "ennrealOfReal": "ENNReal.ofReal",
    "ennrealToReal": "ENNReal.toReal",
    "measurable": "Measurable",
    "measurableSet": "MeasurableSet",
    "summable": "Summable",
    "continuous": "Continuous",
    "dirac": "MeasureTheory.Measure.dirac",
    "isProbabilityMeasure": "MeasureTheory.IsProbabilityMeasure",
    "setOf": "setOf",
    "decide": "decide",
}
FIXED_CALLS = {
    "min": ("min", 2),
    "max": ("max", 2),
    "mapList": ("List.map", 2),
    "filter": ("Finset.filter", 2),
    "image": ("Finset.image", 2),
    "foldl": ("List.foldl", 3),
    "powNat": ("HPow.hPow", 2),
    "rpow": ("Real.rpow", 2),
    "complexMk": ("Complex.mk", 2),
    "integrable": ("MeasureTheory.Integrable", 2),
    "measureMap": ("MeasureTheory.Measure.map", 2),
    "measureRestrict": ("MeasureTheory.Measure.restrict", 2),
    "pair": ("Prod.mk", 2),
    "sumLeft": ("Sum.inl", 1),
    "sumRight": ("Sum.inr", 1),
    "sumCases": ("Sum.elim", 3),
    "optionCases": ("Option.elim", 3),
    "foldr": ("List.foldr", 3),
    "filterList": ("List.filter", 2),
    "listGet": ("List.get", 2),
    "orderedSum": ("Pilot.sum", 2),
    "binary": ("Pilot.binary", 1),
    "natValue": ("Pilot.natValue", 1),
    "natRec": ("Nat.rec", 3),
    "listRec": ("List.rec", 3),
    "singleton": ("Singleton.singleton", 1),
}
ATOMS = {
    "true": "True",
    "false": "False",
    "boolTrue": "true",
    "boolFalse": "false",
    "unit": "()",
    "none": "Option.none",
    "nil": "List.nil",
    "emptyFinset": "∅",
    "univ": "Finset.univ",
    "pi": "Real.pi",
    "volume": "MeasureTheory.volume",
    "ennrealTop": "⊤ : ENNReal",
    "erealTop": "⊤ : EReal",
}
BASIC_BOREL = "Mathlib.MeasureTheory.Constructions.BorelSpace.Real"
COMPLEX_BASIC = "Mathlib.Data.Complex.Basic"
REAL_TOPOLOGY = (
    "Mathlib.Topology.Instances.Real",
    "Mathlib.Topology.Instances.NNReal",
    "Mathlib.Topology.Instances.ENNReal",
    "Mathlib.Topology.Instances.EReal",
)
IMPORTS = {
    "rat": "Mathlib.Data.Real.Basic",
    "Real": "Mathlib.Data.Real.Basic",
    "Complex": COMPLEX_BASIC,
    "complexRe": COMPLEX_BASIC,
    "complexIm": COMPLEX_BASIC,
    "complexMk": COMPLEX_BASIC,
    "Rat": "Mathlib.Data.Rat.Defs",
    "ENNReal": "Mathlib.Data.ENNReal.Basic",
    "NNReal": "Mathlib.Data.Real.NNReal",
    "EReal": "Mathlib.Data.Real.EReal",
    "realToNNReal": "Mathlib.Data.Real.NNReal",
    "ennrealOfReal": "Mathlib.Data.ENNReal.Real",
    "ennrealToReal": "Mathlib.Data.ENNReal.Real",
    "ennrealTop": "Mathlib.Data.ENNReal.Basic",
    "erealTop": "Mathlib.Data.Real.EReal",
    "log": "Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "sin": "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "cos": "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "rpow": "Mathlib.Analysis.SpecialFunctions.Pow.Real",
    "continuous": REAL_TOPOLOGY,
    "tendstoAtTop": (*REAL_TOPOLOGY, "Mathlib.Order.Filter.AtTopBot"),
    # A measurable map may take values in a space of measures, as in
    # randomized strategies. Import its measurable-space instance.
    "measurable": (BASIC_BOREL, "Mathlib.MeasureTheory.Measure.GiryMonad"),
    "measurableSet": (BASIC_BOREL, "Mathlib.MeasureTheory.MeasurableSpace.Defs"),
    "summable": ("Mathlib.Topology.Algebra.InfiniteSum.Basic", "Mathlib.Topology.Instances.Real"),
    "measureRestrict": (BASIC_BOREL, "Mathlib.MeasureTheory.Measure.Restrict"),
    "integrable": (BASIC_BOREL, "Mathlib.MeasureTheory.Function.L1Space"),
    "measureMap": (BASIC_BOREL, "Mathlib.MeasureTheory.Measure.MeasureSpace"),
    "dirac": (BASIC_BOREL, "Mathlib.MeasureTheory.Measure.Dirac"),
    "isProbabilityMeasure": (BASIC_BOREL, "Mathlib.MeasureTheory.Measure.Typeclasses"),
    "measureReal": (BASIC_BOREL, "Mathlib.MeasureTheory.Measure.MeasureSpace", "Mathlib.Data.ENNReal.Real"),
    "withMeasurableSpace": "Mathlib.MeasureTheory.MeasurableSpace.Defs",
    "Measure": "Mathlib.MeasureTheory.Measure.MeasureSpaceDef",
    "volume": "Mathlib.MeasureTheory.Measure.Lebesgue.Basic",
    "Set": "Mathlib.Data.Set.Basic",
    "setOf": "Mathlib.Data.Set.Basic",
    "range": "Mathlib.Data.Set.Basic",
    "finsetRange": "Mathlib.Algebra.BigOperators.Fin",
    "listRange": "Mathlib.Data.List.Range",
    "Multiset": "Mathlib.Data.Multiset.Basic",
    "listToMultiset": "Mathlib.Data.Multiset.Basic",
    "Finset": "Mathlib.Data.Finset.Basic",
    "filter": "Mathlib.Data.Finset.Basic",
    "singleton": "Mathlib.Data.Finset.Basic",
    "emptyFinset": "Mathlib.Data.Finset.Basic",
    "univ": "Mathlib.Data.Fintype.Basic",
    "image": "Mathlib.Data.Finset.Image",
    "card": "Mathlib.Data.Finset.Card",
    "listToFinset": "Mathlib.Data.Finset.Basic",
    "listSum": "Mathlib.Algebra.BigOperators.Group.List",
    "nodup": "Mathlib.Data.List.Nodup",
    "sqrtTotal": "Mathlib.Data.Real.Sqrt",
    "sqrtAbs": "Mathlib.Data.Real.Sqrt",
    "pi": "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
    "exp": "Mathlib.Analysis.SpecialFunctions.Exp",
    "integral": "Mathlib.MeasureTheory.Integral.Bochner",
    "lintegral": "Mathlib.MeasureTheory.Integral.Lebesgue",
    # Operand types can be inferred from public fields. Their instances must
    # not depend on incidental imports in a particular problem's reference.
    "sSup": ("Mathlib.Data.Real.Archimedean", "Mathlib.Data.Nat.Lattice"),
    "sInf": ("Mathlib.Data.Real.Archimedean", "Mathlib.Data.Nat.Lattice"),
    "tsum": ("Mathlib.Topology.Algebra.InfiniteSum.Basic", "Mathlib.Topology.Instances.Real"),
    "sum": "Mathlib.Algebra.BigOperators.Fin",
    "prod": "Mathlib.Algebra.BigOperators.Fin",
    "sumIn": "Mathlib.Algebra.BigOperators.Fin",
    "prodIn": "Mathlib.Algebra.BigOperators.Fin",
}


def _label(s):
    if not isinstance(s, str) or not s.strip() or len(s) > 256:
        raise Invalid("A label must be a nonempty string of at most 256 characters")
    return s


def _normal(s):
    return "".join(ch for ch in unicodedata.normalize("NFKC", s).casefold() if ch.isalnum())


def _legacy_aliases(public):
    """Reconstruct old binding labels privately, without adding them to schema exports."""
    pid = public["problem"]
    names = meanings.legacy_catalogue()[pid]
    fields = {key: dict(info, aliases=[]) for key, info in public["fields"].items()}
    if public.get("interface") == "r20":
        from unified import r20
        return r20.legacy_aliases(pid, fields, names)
    _field_aliases(pid, fields)
    if basis.pilot.has_reference(pid):
        observation._pilot_aliases(pid, {"fields": fields})
    return {key: [names[key], *field["aliases"]] for key, field in fields.items()}


class Compiler:
    def __init__(self, public, bindings, *, annotations=None):
        self.annotations = annotations
        self.public = public
        self.mapping = {}
        self.imports = set()
        self.nodes = 0
        self.nonempty_indices = set()
        fields = public["fields"]
        if not isinstance(bindings, dict) or len(bindings) > 512:
            raise Invalid("bindings must be an object of local field names")
        legacy = None
        for key, claim in bindings.items():
            _label(key)
            if isinstance(claim, str):
                claim = {"coordinate": claim}
            if (
                not isinstance(claim, dict)
                or not claim
                or set(claim) - {"coordinate", "meaning", "owner"}
            ):
                raise Invalid("Each binding needs a coordinate or a meaning")
            direct = claim.get("coordinate")
            owner = _label(claim["owner"]) if "owner" in claim else None
            matches = []
            if "meaning" in claim:
                wording = _normal(_label(claim["meaning"]))
                old_label = meanings.HAN.search(wording)
                if old_label and legacy is None:
                    legacy = _legacy_aliases(public)
                for name, field in fields.items():
                    if owner is not None and owner != field["owner"]:
                        continue
                    words = legacy[name] if old_label else field["aliases"]
                    previous = meanings.replay_label(public.get("problem"), name, field.get("meaning"))
                    if (previous and wording == _normal(previous)) or any(wording == _normal(word) for word in words):
                        matches.append(name)
                # Public submissions bind by the field description. A raw identifier
                # alone is sufficient only if it is also the published meaning.
                if annotations is not None and not old_label and len(matches) == 1:
                    current = fields[matches[0]]["meaning"]
                    previous = meanings.replay_label(public.get("problem"), matches[0], current)
                    if wording != _normal(current) and not (previous and wording == _normal(previous)):
                        raise Invalid(f"bindings.{key}.meaning must use the published English description.")
            if direct is not None:
                _label(direct)
                if direct not in fields:
                    raise Unaligned("Unknown public coordinate for " + key, key)
                if "owner" in claim and fields[direct]["owner"] != claim["owner"]:
                    raise Unaligned("The field owner does not match the coordinate of " + key, key)
                if matches and direct not in matches:
                    raise Unaligned("Declared meaning conflicts with the coordinate of " + key, key)
                self.mapping[key] = direct
            else:
                if "meaning" not in claim:
                    raise Invalid("Each binding needs a coordinate or a meaning")
                if len(matches) != 1:
                    raise Unaligned("Need an unambiguous public coordinate for " + key, key)
                self.mapping[key] = matches[0]

    def visit(self, depth):
        self.nodes += 1
        if self.nodes > 20000 or depth > 95:
            raise Invalid("Whole-model AST exceeds the expression limit")

    def require_imports(self, op):
        modules = IMPORTS.get(op, ())
        self.imports.update((modules,) if isinstance(modules, str) else modules)

    def _measurable_scope(self, args, ty, val, body):
        # A single local instance taken directly from the same public parameter
        # as its carrier. Do not accept arbitrary participant instance terms.
        domain, instance, inner = args
        if not (
            isinstance(domain, list) and len(domain) == 3
            and domain[:2] == ["typeField", ["parameter"]]
            and isinstance(instance, list) and len(instance) == 3
            and instance[:2] == ["field", ["parameter"]]
        ):
            raise Invalid("Expected public parameter fields for the carrier and its measurable space")
        carrier, measure = ty(domain), val(instance)

        def descriptor(term):
            key = term[2]
            return self.public["fields"][self.mapping.get(key, key)]

        base, space = descriptor(domain), descriptor(instance)
        if not (
            base["owner"] == space["owner"]
            and base["owner"].rsplit(".", 1)[-1] == "Parameter"
            and base["type"] == "Type"
            and space["type"].split() == ["MeasurableSpace", base["name"]]
        ):
            raise Invalid("The measurable space must be declared for this public carrier")
        return f"(letI : MeasurableSpace {carrier} := {measure}; {body(inner)})"

    def typ(self, t, env, roots, depth=0):
        self.visit(depth)
        if isinstance(t, str) and t in BASIC_TYPES:
            self.require_imports(t)
            return "(" + BASIC_TYPES[t] + ")"
        if not isinstance(t, list) or not t or not isinstance(t[0], str):
            raise Invalid("Expected a public type AST")
        op, *args = t
        self.require_imports(op)

        def ty(a):
            return self.typ(a, env, roots, depth + 1)

        def val(a):
            return self.expr(a, env, roots, depth + 1)

        if op == "Fin" and len(args) == 1:
            return "(Fin " + val(args[0]) + ")"
        if op == "Measure" and len(args) == 1:
            return "(MeasureTheory.Measure " + ty(args[0]) + ")"
        if op == "withMeasurableSpace" and len(args) == 3:
            return self._measurable_scope(args, ty, val, ty)
        if op in ("Set", "Finset", "List", "Multiset", "Option") and len(args) == 1:
            return "(" + op + " " + ty(args[0]) + ")"
        if op in ("arrow", "pairType", "sumType") and len(args) == 2:
            return (
                "("
                + ty(args[0])
                + {"arrow": " → ", "pairType": " × ", "sumType": " ⊕ "}[op]
                + ty(args[1])
                + ")"
            )
        if op == "coordType" and args:
            name = _label(args[0])
            if not any(name in self.public[k] for k in ("structures", "variants", "type_notation")):
                raise Invalid("Unknown public record or variant type")
            return "(" + " ".join([name, *(val(a) for a in args[1:])]) + ")"
        if op == "typeField" and len(args) == 2:
            return self.field(self.expr(args[0], env, roots, depth + 1, field_base=True), args[1])
        if op == "subtype" and len(args) == 3:
            n, new = self.bind(args[0], env)
            return (
                "({"
                + n
                + " : "
                + ty(args[1])
                + " // "
                + self.expr(args[2], new, roots, depth + 1)
                + "})"
            )
        if op == "piType" and len(args) == 3:
            n, new = self.bind(args[0], env)
            return (
                "(("
                + n
                + " : "
                + ty(args[1])
                + ") → "
                + self.typ(args[2], new, roots, depth + 1)
                + ")"
            )
        raise Invalid("Unsupported whole-model type operator: " + op)

    def check_local(self, key):
        _label(key)
        if self.annotations is not None and key not in self.annotations["axes"]:
            raise Invalid(f"axes.{key} requires a description of this index, set or local quantity.")

    def bind(self, key, env):
        self.check_local(key)
        var = "v" + str(self.nodes)
        return var, {**env, key: var}

    def field(self, base, key):
        _label(key)
        if self.annotations is not None and key not in self.mapping:
            raise Invalid(f"bindings.{key}.meaning is required for this field.")
        name = self.mapping.get(key, key)
        if name not in self.public["fields"]:
            raise Unaligned("Unrecognised public field: " + key)
        return "(" + name + " " + base + ")"

    def sense(self, t, depth=0):
        self.visit(depth)
        if t in ("min", "max"):
            return "ModelJudge.Sense." + t
        if isinstance(t, list) and len(t) == 4 and t[0] == "if":
            return (
                "(if "
                + self.expr(t[1], {}, {"parameter"}, depth + 1)
                + " then "
                + self.sense(t[2], depth + 1)
                + " else "
                + self.sense(t[3], depth + 1)
                + ")"
            )
        raise Invalid("Expected min, max, or a parameter-dependent sense conditional")

    def _zero_bound(self, fn, env):
        # Only a typed local vector, possibly projected from a pair. Restrict
        # the length to a public parameter field, never a participant term.
        path = []
        while isinstance(fn, list) and len(fn) == 2 and fn[0] in ("fst", "snd"):
            path.append(1 if fn[0] == "fst" else 2)
            fn = fn[1]
        if not (isinstance(fn, list) and len(fn) == 2 and fn[0] == "var" and isinstance(fn[1], str)):
            return None
        ty = env.get(("binder", env.get(fn[1])))
        for n in reversed(path):
            if not (isinstance(ty, list) and len(ty) == 3 and ty[0] == "pairType"):
                return None
            ty = ty[n]
        if not (isinstance(ty, list) and len(ty) == 3 and ty[0] == "arrow" and ty[2] == "Real"):
            return None
        index = ty[1]
        if not (isinstance(index, list) and len(index) == 2 and index[0] == "Fin"):
            return None
        bound = index[1]
        if isinstance(bound, list) and len(bound) == 3 and bound[:2] == ["field", ["parameter"]]:
            return self.field("p", bound[2])
        return None

    def expr(self, t, env, roots, depth=0, *, field_base=False):
        self.visit(depth)
        if type(t) is int and abs(t) <= 10**12:
            return f"({t})"
        if not isinstance(t, list) or not t or not isinstance(t[0], str):
            raise Invalid("Expected an integer or a mathematical operator array")
        op, *args = t

        def val(a):
            return self.expr(a, env, roots, depth + 1)

        def ty(a):
            return self.typ(a, env, roots, depth + 1)

        def call(code, parts):
            return "(" + " ".join([code, *parts]) + ")"

        self.require_imports(op)
        # Records are described field by field. A bare scalar, function or
        # tuple projection has no named field, so require its own description.
        if self.annotations is not None and not field_base:
            path = []
            node = t
            while isinstance(node, list) and len(node) == 2 and node[0] in ("fst", "snd"):
                path.append(node[0])
                node = node[1]
            if isinstance(node, list) and len(node) == 1 and isinstance(node[0], str) and node[0] in ROOTS:
                key = ".".join([node[0], *reversed(path)])
                if key not in self.annotations["roots"]:
                    raise Invalid(f"roots.{key} requires a description of this quantity.")
        if op in ROOTS and not args:
            if op not in roots:
                raise Invalid("This expression cannot read " + op)
            return ROOTS[op]
        if op in ATOMS and not args:
            return "(" + ATOMS[op] + ")"
        if op == "var" and len(args) == 1:
            name = _label(args[0])
            if name not in env:
                raise Invalid("Unbound local variable: " + name)
            return env[name]
        if op == "field" and len(args) == 2:
            return self.field(self.expr(args[0], env, roots, depth + 1, field_base=True), args[1])
        if op == "aeForall" and len(args) == 4:
            # Bound variables and all expressions use the closed AST compiler.
            # Public contracts are supplied by the checker, never the submission.
            self.imports.update((BASIC_BOREL, "Mathlib.MeasureTheory.Measure.MeasureSpace"))
            n, scoped = self.bind(args[0], env)
            domain = ty(args[1])
            scoped[("binder", n)] = args[1]
            measure = val(args[2])
            predicate = self.expr(args[3], scoped, roots, depth + 1)
            return f"(Filter.Eventually (fun {n} : {domain} => {predicate}) (MeasureTheory.ae {measure}))"
        if op == "boolPlanCases" and len(args) == 6:
            if not self.public.get("plan_cases") or "raw" not in roots:
                raise Invalid("Expected a public Bool-indexed plan in a decision expression")
            result_type, plan, left_key, left_expr, right_key, right_expr = args
            target, param, subject = ty(result_type), val(["parameter"]), val(plan)
            left, left_env = self.bind(left_key, env)
            no = self.expr(left_expr, left_env, roots, depth + 1)
            right, right_env = self.bind(right_key, env)
            yes = self.expr(right_expr, right_env, roots, depth + 1)
            # An ordinary if cannot narrow GPlan p to the selected record type.
            # Both handlers are elaborated at their own concrete plan type.
            return (
                f"(Bool.casesOn (motive := fun flag => GPlan flag → {target}) {param} "
                f"(fun {left} => {no}) (fun {right} => {yes}) {subject})"
            )
        if op == "app" and 2 <= len(args) <= 32:
            if len(args) == 2 and type(args[1]) is int and args[1] == 0 and "raw" in roots:
                bound = self._zero_bound(args[0], env)
                if bound is not None:
                    self.nonempty_indices.add(bound)
                    fn = val(args[0])
                    return f"(if idxProof : 0 < {bound} then {fn} ⟨0,idxProof⟩ else (0 : ℝ))"
            return call(val(args[0]), map(val, args[1:]))
        if op == "withMeasurableSpace" and len(args) == 3:
            return self._measurable_scope(args, ty, val, val)
        if op == "measureReal" and len(args) == 2:
            # Mathlib 4.8 uses (μ s).toReal for the real-valued measure.
            return call("ENNReal.toReal", [call(val(args[0]), [val(args[1])])])
        if op == "tendstoAtTop" and len(args) == 2:
            return call("Filter.Tendsto", [val(args[0]), "Filter.atTop", call("nhds", [val(args[1])])])
        if (
            op == "rat"
            and len(args) == 2
            and all(type(n) is int and abs(n) <= 10**12 for n in args)
            and args[1] > 0
        ):
            return f"(({args[0]} : ℝ) / {args[1]})"
        if op == "as" and len(args) == 2:
            return "(" + val(args[1]) + " : " + ty(args[0]) + ")"
        if op == "cast" and len(args) == 2:
            return "(↑(" + val(args[1]) + ") : " + ty(args[0]) + ")"
        if op in ("and", "or") and len(args) >= 2:
            return "(" + (" " + INFIX[op] + " ").join(val(a) for a in args) + ")"
        if op in INFIX and len(args) == 2:
            return "(" + val(args[0]) + " " + INFIX[op] + " " + val(args[1]) + ")"
        if op in ("div", "divTotal") and len(args) == 2:
            if op == "div" and not (type(args[1]) is int and args[1] != 0):
                raise Invalid(
                    "Use div with a nonzero literal, or select the explicit totalized divTotal convention"
                )
            return "(" + val(args[0]) + " / " + val(args[1]) + ")"
        if op in UNARY and len(args) == 1:
            a = val(args[0])
            return call(UNARY[op], [call("abs", [a]) if op == "sqrtAbs" else a])
        if op in FIXED_CALLS and len(args) == FIXED_CALLS[op][1]:
            if op == "powNat":
                return "(" + val(args[0]) + " ^ (" + val(args[1]) + " : Nat))"
            return call(FIXED_CALLS[op][0], map(val, args))
        if op == "if" and len(args) == 3:
            return "(if " + val(args[0]) + " then " + val(args[1]) + " else " + val(args[2]) + ")"
        if op == "ifProof" and len(args) == 4:
            name, scoped = self.bind(args[0], env)
            cond = val(args[1])
            yes = self.expr(args[2], scoped, roots, depth + 1)
            no = self.expr(args[3], scoped, roots, depth + 1)
            return "(if " + name + " : " + cond + " then " + yes + " else " + no + ")"
        if op == "tuple" and len(args) >= 1:
            return "⟨" + ", ".join(val(a) for a in args) + "⟩"
        if op == "constructor" and args:
            name = _label(args[0])
            if name not in self.public["constructors"]:
                raise Invalid("Unknown public variant constructor")
            return call(name, map(val, args[1:]))
        if op == "natFold" and len(args) == 4:
            acc, base, step, n = args
            return (
                "(Nat.rec (motive := fun _ => "
                + ty(acc)
                + ") "
                + val(base)
                + " "
                + val(step)
                + " "
                + val(n)
                + ")"
            )
        if op == "match" and len(args) >= 2:
            subject = val(args[0])
            branches = []
            for branch in args[1:]:
                if (
                    not isinstance(branch, list)
                    or len(branch) != 3
                    or not isinstance(branch[1], list)
                ):
                    raise Invalid("Expected [constructor, local names, body] in a match")
                ctor = _label(branch[0])
                if ctor not in self.public["constructors"]:
                    raise Invalid("Unknown public variant constructor")
                names = [_label(k) for k in branch[1]]
                for key in names:
                    self.check_local(key)
                if len(set(names)) != len(names) or len(names) > 32:
                    raise Invalid("Invalid constructor pattern bindings")
                self.visit(depth)
                pattern = {k: f"arg{self.nodes}_{j}" for j, k in enumerate(names)}
                body = self.expr(branch[2], {**env, **pattern}, roots, depth + 1)
                branches.append("| " + " ".join([ctor, *pattern.values()]) + " => " + body)
            return "(match " + subject + " with " + " ".join(branches) + ")"
        if op == "let" and len(args) == 4:
            n, new = self.bind(args[0], env)
            return (
                "(let "
                + n
                + " : "
                + ty(args[1])
                + " := "
                + val(args[2])
                + "; "
                + self.expr(args[3], new, roots, depth + 1)
                + ")"
            )
        if op in (
            "forall",
            "exists",
            "lambda",
            "sum",
            "prod",
            "sumIn",
            "prodIn",
            "integral",
            "lintegral",
        ) and len(args) in (3, 4):
            measure = op in ("integral", "lintegral")
            finite = op in ("sumIn", "prodIn")
            if (len(args) == 4) != (measure or finite):
                raise Invalid("Wrong binder arity for " + op)
            n, new = self.bind(args[0], env)
            dom = ty(args[1])
            new[('binder', n)] = args[1]
            body = self.expr(args[-1], new, roots, depth + 1)
            if finite:
                sign = "∑" if op == "sumIn" else "∏"
                return (
                    "("
                    + sign
                    + " "
                    + n
                    + " in ("
                    + val(args[2])
                    + " : Finset "
                    + dom
                    + "), "
                    + body
                    + ")"
                )
            if measure:
                sign = "∫" if op == "integral" else "∫⁻"
                return "(" + sign + " " + n + " : " + dom + ", " + body + " ∂" + val(args[2]) + ")"
            sign = {"forall": "∀", "exists": "∃", "lambda": "fun", "sum": "∑", "prod": "∏"}[op]
            return (
                "("
                + sign
                + " "
                + n
                + " : "
                + dom
                + (" => " if op == "lambda" else ", ")
                + body
                + ")"
            )
        if op == "finNextOr" and len(args) == 4:
            # Bind the index once to keep term size linear when nextOr is nested.
            i = "idx" + str(self.nodes)
            h = "bound" + str(self.nodes)
            fn, index, bound, default = map(val, args)
            return (
                "(let "
                + i
                + " := "
                + index
                + "; if "
                + h
                + " : "
                + i
                + ".val+1 < "
                + bound
                + " then "
                + fn
                + " ⟨"
                + i
                + ".val+1,"
                + h
                + "⟩ else "
                + default
                + ")"
            )
        raise Invalid("Unknown whole-model operator or wrong arity: " + op)


def _formula_sections(formulas):
    if not isinstance(formulas, list) or not 1 <= len(formulas) <= 1024:
        raise Invalid("formulas must be a nonempty array of at most 1024 items")
    groups = {"input": [], "constraint": [], "objective": []}
    ids = set()
    for entry in formulas:
        if (
            not isinstance(entry, dict)
            or not {"kind", "meaning", "expr"} <= entry.keys()
            or entry.keys() - {"kind", "meaning", "expr", "id"}
        ):
            raise Invalid("Each formula needs kind, meaning, and expr; id is optional")
        kind = entry["kind"]
        if not isinstance(kind, str) or kind not in groups:
            raise Invalid("A formula kind must be input, constraint, or objective")
        meaning = entry["meaning"]
        if not isinstance(meaning, str) or not meaning.strip() or len(meaning) > 16384:
            raise Invalid("Each formula needs a nonempty text meaning of at most 16384 characters")
        if "id" in entry:
            key = _label(entry["id"])
            if key in ids:
                raise Invalid("Repeated local formula id")
            ids.add(key)
        groups[kind].append(entry["expr"])
    if len(groups["objective"]) != 1:
        raise Invalid("Exactly one whole-model objective is required")

    def together(items):
        if not items:
            return ["true"]
        if len(items) == 1:
            return items[0]
        return ["and", *items]

    return {
        "accepts": together(groups["input"]),
        "feasible": together(groups["constraint"]),
        "value": groups["objective"][0],
    }


def compile_model(doc, public):
    if not isinstance(doc, dict) or doc.get("version") != "whole-model-1":
        raise Invalid("Expected whole-model-1")
    try:
        meanings.check_whole(doc)
    except ValueError as exc:
        raise Invalid(str(exc)) from exc
    annotations = {"axes": doc["axes"], "roots": doc["roots"]}
    doc = {k: v for k, v in doc.items() if k not in annotations}
    supplement = {}
    if "mathematical_rows" in doc:
        from unified import counter41
        try:
            supplement = counter41.validate(public["problem"], doc.pop("mathematical_rows"))
        except ValueError as exc:
            raise Invalid(str(exc)) from exc
    doc.update(_formula_sections(doc.pop("formulas")))
    required = {"version", "sense", "accepts", "feasible", "value"}
    if not required <= doc.keys() or doc.keys() - required - {"observe", "bindings", "raw_type"}:
        raise Invalid("Unexpected or missing whole-model fields")
    c = Compiler(public, doc["bindings"], annotations=annotations)
    roots = set(ROOTS)
    # An optional, closed history operator for a trace that includes its
    # initial snapshot. It can only add obligations to the submitted rows.
    history = False
    body = doc["feasible"]
    if (public["problem"] == "P0495" and isinstance(body, list) and len(body) >= 3
            and body[0] == "and" and body[1] == ["recordedDispatch", ["input"], ["raw"]]):
        history = True
        body = body[2] if len(body) == 3 else ["and", *body[2:]]
        if doc.get("observe", ["raw"]) != ["dispatchOutput", ["raw"]] or doc.get("raw_type") != "Plan":
            raise Invalid("A recorded dispatch requires Plan and dispatchOutput")
    elif public["problem"] == "P0495" and doc.get("observe") == ["dispatchOutput", ["raw"]]:
        raise Invalid("Missing recordedDispatch trace")
    return {
        **({"mathematical_rows": supplement} if supplement else {}),
        **({"dispatch_trace": True} if history else {}),
        "accepts": c.expr(doc["accepts"], {}, {"parameter", "input"}),
        "feasible": ("RecordedDispatch.valid d x ∧ " if history else "") + c.expr(body, {}, roots),
        "observe": "RecordedDispatch.output x" if history else c.expr(doc.get("observe", ["raw"]), {}, roots),
        "value": c.expr(doc["value"], {}, roots),
        "sense": doc["sense"],
        "sense_term": c.sense(doc["sense"]),
        "raw_type": c.typ(doc.get("raw_type", "Plan"), {}, {"parameter", "input"}),
        "imports": tuple(sorted(c.imports)),
        "mapping": c.mapping,
        **({"nonempty_indices": sorted(c.nonempty_indices)} if c.nonempty_indices else {}),
    }
