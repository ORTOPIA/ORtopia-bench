"""Read the versioned external AST. Never splice an expression string into Lean."""
import json
import re

import alignment


class ASTError(ValueError):
    pass


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ASTError(f"Duplicate JSON key {key!r}")
        result[key] = value
    return result


def keys(obj, required, optional=()):
    if not isinstance(obj, dict) or not set(required) <= obj.keys() <= set(required) | set(optional):
        raise ASTError(f"Expected fields {required}, optionally {optional}")


def symbol(value):
    if not isinstance(value, str) or not re.fullmatch("[a-z][A-Za-z0-9]{0,47}", value):
        raise ASTError(f"Invalid local symbol {value!r}")
    return value


SORTS = {"scalar": "p.num.R", "bool": "Bool", "prop": "Prop"}
OPS = {"add": ("scalar", "scalar"), "sub": ("scalar", "scalar"), "mul": ("scalar", "scalar"),
       "le": ("scalar", "prop"), "lt": ("scalar", "prop"), "ge": ("scalar", "prop"),
       "gt": ("scalar", "prop"), "implies": ("prop", "prop")}
BINDERS = {"all": ("allN", "prop"), "some": ("someN", "prop"), "sum": ("sumN", "scalar")}


def conjuncts(node, path=()):
    if not isinstance(node, list) or not node or node[0] != "and":
        yield path, node
        return
    for i, child in enumerate(node[1:], 1):
        yield from conjuncts(child, path + (i,))


def expression_compiler(fields, axes):
    def term(t, env, inputs_only, expected=None, depth=0):
        if depth > 80:
            raise ASTError("Expression exceeds pilot nesting limit")
        def finish(sort, source):
            if expected is not None and expected != sort:
                raise ASTError(f"Expected {expected}, got {sort}")
            return sort, source
        if type(t) is int and t in (0, 1):
            return finish("scalar", f"(.leaf ({t} : p.num.R))")
        if not isinstance(t, list) or not t or not isinstance(t[0], str):
            raise ASTError("Expected an AST operator or a numeric literal 0/1")
        op, args = t[0], t[1:]
        def child(i, sort=None):
            return term(args[i], env, inputs_only, sort, depth + 1)[1]
        if op == "at" and args and isinstance(args[0], str) and args[0] in fields:
            field = fields[args[0]]
            if inputs_only and field["group"] != "input":
                raise ASTError("Input acceptance may only read input data")
            idx = [env.get(symbol(a)) for a in args[1:]]
            if any(v is None for v in idx) or [v[0] for v in idx] != field["axes"]:
                raise ASTError(f"{args[0]} expects {field['axes']}, got indices {args[1:]}")
            base = "d" if field["group"] == "input" else "x"
            access = " ".join([base + ".«" + args[0] + "»", *(v[1] for v in idx)])
            return finish(field["sort"], f"(.leaf ({access}))")
        if op in BINDERS and len(args) == 3:
            local, axis, body = args
            symbol(local)
            if not isinstance(axis, str) or axis not in axes:
                raise ASTError(f"Unknown binder domain {axis!r}")
            constructor, sort = BINDERS[op]
            # Generate fresh Lean binder names even when the source shadows a name.
            fresh = "idx" + str(1 + max((int(n[3:]) for _, n in env.values()), default=-1))
            body_code = term(body, {**env, local: (axis, fresh)}, inputs_only, sort, depth + 1)[1]
            return finish(sort, f"(.{constructor} p.{alignment.AXIS[axis]} (fun {fresh} => {body_code}))")
        if op == "true" and not args:
            return finish("prop", "(.leaf True)")
        if op == "bool" and len(args) == 1 and type(args[0]) is bool:
            return finish("bool", "(.leaf true)" if args[0] else "(.leaf false)")
        if op == "nat" and len(args) == 1:
            return finish("prop", f"(.natValue {child(0, 'scalar')})")
        if op == "binary" and len(args) == 1:
            return finish("prop", f"(.binary {child(0, 'scalar')})")
        if op == "and" and len(args) >= 2:
            parts = [child(i, "prop") for i in range(len(args))]
            result = parts.pop()
            for part in reversed(parts):
                result = f"(.conj {part} {result})"
            return finish("prop", result)
        if op in OPS and len(args) == 2:
            operand, result = OPS[op]
            left, right = child(0, operand), child(1, operand)
            if op in ("ge", "gt"):
                left, right = right, left
            constructor = {"ge": "le", "gt": "lt", "implies": "impl"}.get(op, op)
            return finish(result, f"(.{constructor} {left} {right})")
        if op == "eq" and len(args) == 2:
            sort, left = term(args[0], env, inputs_only, depth=depth + 1)
            return finish("prop", f"(.eqv {left} {child(1, sort)})")
        if op == "if" and len(args) == 3:
            cond = args[0]
            if not isinstance(cond, list) or len(cond) != 3 or cond[0] != "eq":
                raise ASTError("The pilot supports branching on Boolean equality")
            l, r = (term(c, env, inputs_only, "bool", depth + 1)[1] for c in cond[1:])
            sort, yes = term(args[1], env, inputs_only, depth=depth + 1)
            return finish(sort, f"(.branch {l} {r} {yes} {child(2, sort)})")
        raise ASTError(f"Unsupported operator, field or arity: {op!r}")

    return term


def compile_model(pid, raw, rows, parts=None):
    try:
        doc = json.loads(raw.decode("utf-8-sig"), object_pairs_hook=unique_keys)
    except RecursionError as error:
        raise ASTError("JSON nesting is too deep") from error
    keys(doc, ("format", "problem", "sense", "formulas"), ("fields",))
    if doc["format"] != "rco-ast-1" or doc["problem"] != pid or doc["sense"] not in ("min", "max"):
        raise ASTError("Wrong version, problem ID or optimization direction")
    axes = {a for role in alignment.ROLES[pid].values() for a in role.axes}
    fields, metadata = {}, []
    declarations = doc.get("fields")
    # Undeclared local fields cannot be inferred here. In shared scope an "at"
    # node refers to an existing Contract projection with its existing type.
    direct = "fields" not in doc
    if direct:
        sorts = {lean: sort for sort, lean in SORTS.items()}
        fields = {r.field: {"axes":list(r.axes), "group":r.group, "sort":sorts[r.lean_type]}
                  for r in alignment.ROLES[pid].values()}
    else:
        if not isinstance(declarations, list):
            raise ASTError("fields must be a list")
        for field in declarations:
            keys(field, ("name", "group", "axes", "sort", "unit"), ("role",))
            name = symbol(field["name"])
            group, order, sort, unit = (field[k] for k in ("group", "axes", "sort", "unit"))
            if name in fields or group not in ("input", "output", "aux") or not isinstance(sort, str) or sort not in SORTS:
                raise ASTError(f"{name}: duplicate, invalid group or sort")
            if not isinstance(order, list) or any(not isinstance(a, str) or a not in axes for a in order):
                raise ASTError(f"{name}: invalid index domains")
            role = field.get("role", "?" + group)
            if not isinstance(unit, str) or not re.fullmatch("[a-z][a-z0-9-]*", unit):
                raise ASTError(f"{name}: invalid unit")
            if "role" in field and (not isinstance(role, str) or not re.fullmatch("[a-z][a-z0-9-]*", role)):
                raise ASTError(f"{name}: invalid role")
            fields[name] = field
            metadata.append(f"--@bind {name} {role} {','.join(order) or '-'} {unit}")

    term = expression_compiler(fields, axes)
    required = ["accepts", *rows, "objective"]
    keys(doc["formulas"], required)
    lines = []
    for row in required:
        try:
            code = term(doc["formulas"][row], {}, row == "accepts", "scalar" if row == "objective" else "prop")[1]
        except ASTError as error:
            raise ASTError(f"{row}: {error}") from error
        if parts is not None and row in ("accepts", "integrality"):
            parts[row] = [(path, term(node, {}, row == "accepts", "prop")[1])
                          for path, node in conjuncts(doc["formulas"][row])]
        args = "d" if row == "accepts" else "d x"
        lines.append(f"  {row} := fun {args} => ModelAST.eval p.num {code}")

    body = "\n".join(lines) + "\n  sense := ." + doc["sense"] + "\n"
    if direct:
        return ("import Contract\nimport ModelAST\nopen Contract Pilot\n"
                "def Candidate.model (p : Parameter) : Form p where\n" + body), None

    # Only after all submitted expressions type-check locally, bind their fields.
    header = "\n".join(metadata)
    mapping = alignment.bindings(pid, header)
    for key, binding in mapping.items():
        role = alignment.ROLES[pid][key]
        field = fields[binding["field"]]
        if field["group"] != role.group or SORTS[field["sort"]] != role.lean_type:
            raise alignment.Unresolved(f"{field['name']}: sort/group incompatible with {key}")
    code = (header + "\nimport SubmissionContract\nimport ModelAST\nopen SubmissionContract Pilot\n"
            "def Submission.model (p : Parameter) : Form p where\n" + body)
    return code, mapping


def strict_result(rows, whole):
    values = [*rows.values(), whole]
    if not rows:
        raise ValueError("Cannot grade an empty row report")
    if all(v == "equivalent" for v in values):
        return "correct"
    return "not-passed" if "different" in values else "unknown"
