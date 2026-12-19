"""Compile real-valued, typed formula-meaning submissions against reviewed native references."""
from collections import defaultdict
from dataclasses import replace
import hashlib
import json
from pathlib import Path
from subprocess import TimeoutExpired
import sys
import tempfile

from . import basis
from .submit_profiles import PROFILES
from . import submit_proofs as proofs
from . import submit_domains as domains_check

sys.path.insert(0, str(basis.LEAN / "evaluation/meaning_pilot"))
import judge
import mapping_feedback
import pairing
import symbol_matching
from counterexample_budget import get_budget
from syntax import Invalid, preflight


def preflight_native(doc):
    return preflight(doc, native=True)


def validate(pid, raw):
    try:
        preflight_native(judge.unpack(raw))
        return {"stage": "valid-syntax", "problem": pid}
    except (ValueError, UnicodeError, RecursionError) as e:
        return {"stage": "invalid-submission", "problem": pid, "reason": str(e)}


def align(profile, pid, doc, declarations, trace):
    folder = basis.rows.problem_dirs()[pid]
    statement = (folder / "problem_description/without_symbols/problem_statement_plain_CN.md").read_text(encoding="utf-8-sig")
    for row in [*declarations, *doc["formulas"]]:
        if "quote" in row and row["quote"] not in statement:
            raise Invalid(f"{row['id']} 的 quote 无法在本题无符号题面中找到")
    axes = {key: meta[0] for key, meta in profile.axes.items()}
    issues = []
    axis_map = trace["axes"]
    for local, meaning in doc["axes"].items():
        hits = judge.candidates(meaning, axes)
        if len(hits) == 1:
            axis_map[local] = next(iter(hits))
        if local not in axis_map or list(axis_map.values()).count(axis_map[local]) > 1:
            issues.append(mapping_feedback.axis_item(local, meaning, "unresolved-axis"))
    if issues:
        raise mapping_feedback.Clarification(issues)
    sorts = {**judge.SORT, "nat": "Nat", "optional-number":"Option ℝ", "real-set":"Set ℝ"}
    for value_axis in axes:
        for sort in ("index","embedding","binary-vector-set","real-vector-set"):
            sorts[sort+":"+value_axis]=sort+":"+value_axis
    roles = {}
    aliases = {}
    for key, (words, axis_order, kind, sort, _) in profile.symbols.items():
        if sort.startswith("vector-function:"):
            sorts[sort]=sort
        group = "input" if kind == "input" else "output"
        roles[key] = judge.alignment.Role(key, group, tuple(axis_order), "", sorts[sort])
        aliases[key] = words
    typed=[]
    for s in declarations:
        axis=s.get("target_axis",s.get("vector_axis"))
        if s["sort"] == "vector-function":
            signature="vector-function:"+",".join(axis_map[a] for a in s["argument_axes"])
            if signature not in sorts:
                raise Invalid("该题没有接受这些实参数量和分量轴的函数")
            typed.append(dict(s,sort=signature))
        else:
            typed.append(dict(s,sort=s["sort"]+":"+axis_map[axis]) if axis is not None else s)
    match = symbol_matching.resolve(typed, axis_map, roles, aliases, axes, profile.anchors,
                                    sorts, trace, judge.normalize, judge.candidates)
    declared_axes = {s["id"]: [axis_map[a] for a in s["axes"]] for s in declarations}
    for local, role in match.items():
        trace["symbols"][local] = {"reference": role, "axis_order": declared_axes[local]}
    return match, declared_axes


INFIX = {"add": "+", "sub": "-", "mul": "*", "div": "/", "le": "≤", "lt": "<", "ge": "≥", "gt": ">", "eq": "=", "implies": "→"}


def expression(tree, profile, match, declared_axes, axes, env, *, input_only, depth=0):
    if type(tree) is int:
        return f"({tree} : ℝ)"
    op, *args = tree
    def child(i):
        return expression(args[i], profile, match, declared_axes, axes, env, input_only=input_only, depth=depth+1)
    def index_value(index):
        if isinstance(index,str):
            return env[index]
        if index[0]=="indexConst":
            axis=axes[index[1]]; definition=profile.axes[axis]
            if len(definition)!=2 or not definition[1].isdecimal() or index[2]>=int(definition[1]):
                raise Invalid("常量下标必须落在该题固定大小的集合内")
            return f"({index[2]} : Fin {definition[1]})",axis,None
        code=expression(index,profile,match,declared_axes,axes,env,input_only=input_only,depth=depth+1)
        axis=profile.symbols[match[index[1]]][3].split(":",1)[1]
        return code,axis,None
    if op == "rat":
        return f"(({args[0]} : ℝ) / {args[1]})"
    if op == "idxEq":
        left, right = index_value(args[0]), index_value(args[1])
        if left[1:] != right[1:]:
            raise Invalid("比较的子下标必须属于同一父下标")
        return f"({left[0]} = {right[0]})"
    if op == "indexValue":
        return f"((({index_value(args[0])[0]}).val) : ℝ)"
    if op == "hasValue":
        return f"(({child(0)}).isSome = true)"
    if op=="inSet":
        return f"({child(0)} {child(1)})"
    if op=="inVectorSet":
        _,_,kind,_,access=profile.symbols[match[args[0]]]
        if input_only and kind!="input":
            raise Invalid("输入条件引用了决策集合")
        var,card,body,scope=bound_scope(args[1:],profile,axes,env,depth)
        term=expression(body,profile,match,declared_axes,axes,scope,input_only=input_only,depth=depth+1)
        return f"(({access}) (fun {var} : Fin ({card}) => {term}))"
    if op == "valueOr":
        return f"(({child(0)}).getD {child(1)})"
    if op == "applyVectors":
        terms = [child(0)]
        for vector in args[1:]:
            var,card,body,scope = bound_scope(vector,profile,axes,env,depth)
            term = expression(body,profile,match,declared_axes,axes,scope,input_only=input_only,depth=depth+1)
            terms.append(f"(fun {var} : Fin ({card}) => {term})")
        return "("+" ".join(terms)+")"
    if op == "not":
        return f"(¬ {child(0)})"
    if op == "at":
        local = args[0]
        _, order, group, _, accessor = profile.symbols[match[local]]
        if input_only and group != "input":
            raise Invalid(f"输入条件读取决策变量 {local}")
        # For repeated equal axes, preserve occurrence order inside that axis.
        queues = defaultdict(list)
        for axis, index in zip(declared_axes[local], args[1:], strict=True):
            queues[axis].append(index_value(index))
        indices = [queues[a].pop(0) for a in order]
        parents = {idx[0] for idx in indices}
        for _, _, parent in indices:
            if parent is not None and not set(parent).issubset(parents):
                raise Invalid(f"{local} 的子下标与其父下标不一致")
        return "(" + " ".join(["(" + accessor + ")", *(idx[0] for idx in indices)]) + ")"
    if op == "size":
        axis = profile.axes[axes[args[0]]]
        if len(axis) != 2:
            raise Invalid("集合大小随父下标变化")
        return f"(({axis[1]}) : ℝ)"
    if op=="sizeIn":
        axis=profile.axes[axes[args[0]]]
        parent=parent_terms(axis,args[1],env)
        return f"(({axis[1]} {' '.join(parent)}) : ℝ)"
    if op in ("min","max"):
        return f"({op} {child(0)} {child(1)})"
    if op == "abs":
        return f"(abs {child(0)})"
    if op == "pi":
        return "Real.pi"
    if op == "sqrt":
        return f"(Real.sqrt {child(0)})"
    if op == "powNat":
        return f"({child(0)} ^ ({args[1]} : Nat))"
    if op in ("sum", "prod", "all", "some", "sumIn", "allIn", "someIn"):
        var, cardinality, body, scope = bound_scope(args,profile,axes,env,depth)
        term = expression(body, profile, match, declared_axes, axes, scope, input_only=input_only, depth=depth+1)
        binder = {"sum":"∑", "prod":"∏", "all":"∀", "some":"∃", "sumIn":"∑", "allIn":"∀", "someIn":"∃"}[op]
        binder_type = getattr(profile, "binder_types", {}).get(axes[args[1]], f"Fin ({cardinality})")
        return f"({binder} {var} : {binder_type}, {term})"
    if op in INFIX:
        return f"({child(0)} {INFIX[op]} {child(1)})"
    if op == "true":
        return "True"
    if op == "bool":
        return "true" if args[0] else "false"
    if op == "and":
        return "(" + " ∧ ".join(child(i) for i in range(len(args))) + ")"
    if op == "or":
        return "(" + " ∨ ".join(child(i) for i in range(len(args))) + ")"
    if op == "nat":
        return f"(∃ n : Nat, {child(0)} = (n : ℝ))"
    if op == "binary":
        # Bind the child once so nested expressions cannot inflate generated text exponentially.
        return f"(let z := {child(0)}; z = 0 ∨ z = 1)"
    if op in ("if", "ifProp"):
        return f"(if {child(0)} then {child(1)} else {child(2)})"
    raise Invalid(f"不支持的运算 {op!r}")


def bound_scope(args,profile,axes,env,depth):
    name, local, *rest = args
    axis = axes[local]
    definition = profile.axes[axis]
    parent = None
    cardinality = definition[1]
    if len(definition) == 2 and len(rest) == 1:
        body = rest[0]
    elif len(definition) >= 3 and len(rest) == 2:
        parent=parent_terms(definition,rest[0],env)
        cardinality += " " + " ".join(parent)
        body = rest[1]
    else:
        raise Invalid("下标与该集合的父下标类型不匹配")
    var = f"idx{depth}"
    return var,cardinality,body,{**env,name:(var,axis,parent)}


def parent_terms(definition,names,env):
    names=names if isinstance(names,list) else [names]
    if len(definition)<3 or tuple(env[n][1] for n in names)!=tuple(definition[2:]):
        raise Invalid("子集合的父下标类型或顺序不匹配")
    return tuple(env[n][0] for n in names)


def row_pairs(profile, submitted):
    tests, labels = [], []
    standards = list(profile.rows.values())
    for i, row in enumerate(submitted):
        options = {str(j): terms[1] for j, terms in enumerate(standards) if terms[0] == row["kind"]}
        named = judge.candidates(row["meaning"], options)
        quoted = judge.candidates(row["quote"], options) if "quote" in row else set()
        if named and quoted and named != quoted:
            raise mapping_feedback.Clarification([mapping_feedback.formula_item(i, row, "formula-quote-conflict")])
        hits = named or quoted
        if len(hits) > 1:
            raise mapping_feedback.Clarification([mapping_feedback.formula_item(i, row, "ambiguous-formula")])
        labels.append(int(next(iter(hits))) if hits else None)
        tests.extend((i,int(j)) for j in (hits or options))
    return tests, labels


def evaluate(pid, raw, lean, *, whole_only=False):
    profile = PROFILES[pid]
    trace = {"axes": {}, "symbols": {}, "formulas": {}}
    receipt = {"problem": pid, "submission_sha256": hashlib.sha256(raw).hexdigest(), "mapping": trace,
               "whole": "not-graded", "strict_result": "not-graded"}
    try:
        doc = judge.unpack(raw)
        declarations = preflight_native(doc)
        mapping, declared = align(profile, pid, doc, declarations, trace)
        rows = doc["formulas"]
        terms = [expression(row["expr"], profile, mapping, declared, trace["axes"], {},
                            input_only=row["kind"]=="input") for row in rows]
        guards = []
        for i,row in enumerate(rows):
            def render(node,env,depth):
                return expression(node,profile,mapping,declared,trace["axes"],env,input_only=row["kind"]=="input",depth=depth)
            def bind(args,env,depth):
                return bound_scope(args,profile,trace["axes"],env,depth)
            guards.extend(domains_check.collect(i,row["kind"],row["expr"],render,bind))
        pairs, labels = (None, None) if whole_only else row_pairs(profile, rows)
    except symbol_matching.Unmapped as exc:
        feedback = mapping_feedback.for_return(doc, trace, exc, len(profile.symbols))
        return dict(receipt, stage="mapping-unresolved", submission_feedback=feedback, reason=str(exc))
    except (ValueError, RecursionError, UnicodeError) as exc:
        return dict(receipt, stage="invalid-submission", reason=str(exc))
    folder = basis.rows.problem_dirs()[pid]
    if basis.binding(pid, folder) != "paper-reference":
        raise RuntimeError(f"{pid}: expected a pinned native whole reference")
    receipt["reference_digests"] = json.loads((folder / "lean/WholeReference.lock.json").read_bytes())
    if not lean:
        raise RuntimeError("需要 Lean 4.8.0")
    budget = get_budget()
    bank = profile.witnesses
    profile = replace(profile, witnesses=bank[:budget])
    receipt["counterexample_search"] = {"budget": budget, "available_points": len(bank),
                                        "selected_points": len(profile.witnesses),
                                        "strategy": "trusted-points-and-universal-proofs"}
    with tempfile.TemporaryDirectory(prefix="rco-native-") as tmp:
        work = Path(tmp)
        if "version 4.8.0," not in basis.rows.run_lean(lean, work, ["--version"]):
            raise RuntimeError("需要 Lean 4.8.0")
        for source in [basis.LEAN/"lean_equivalence/ModelJudge.lean", basis.LEAN/"Reformulation.lean", basis.LEAN/"evaluation/Pilot.lean"]:
            basis.compile_module(lean, work, source)
        compiler = basis.native_runner(pid, lean, folder, work)
        try:
            states, whole, selected = proofs.run(compiler, work, pid, profile, doc, terms, pairs, guards)
        except domains_check.Incomplete as exc:
            return dict(receipt, stage="lean", whole="unknown", strict_result="unknown",
                        arithmetic_domain={"status":"unknown","unproved_formula_ids":[rows[i]["id"] for i in exc.indices]},
                        reason="Lean 尚未证明这些公式在其适用范围内满足除法或实数平方根的定义条件。")
        except TimeoutExpired:
            return dict(receipt, stage="lean", whole="unknown", strict_result="unknown", reason="Lean 证明搜索超时")
    receipt["arithmetic_domain"] = {"status":"proved",
                                    "division_obligations":sum(g.operation == "div" for g in guards),
                                    "sqrt_obligations":sum(g.operation == "sqrt" for g in guards)}
    if whole_only:
        from .only_registered import whole_result
        return whole_result(receipt, whole, coordinate_model=profile.coordinate_model,
                            coordinate_certificate=profile.coordinate_certificate)
    details, inputs = {}, {}
    for j,(tag,(kind, meanings, _)) in enumerate(profile.rows.items()):
        mapped = [i for i,col in selected.items() if col == j]
        claimed = [i for i,label in enumerate(labels) if label == j]
        i = mapped[0] if mapped else claimed[0] if len(claimed)==1 else None
        status = states.get((i,j), "unpaired") if i is not None else "unpaired"
        item = {"status":status, "submitted_ids":[rows[i]["id"]] if i is not None else [], "description":meanings[0]}
        (inputs if kind=="input" else details)[tag] = item
    for i,j in selected.items():
        trace["formulas"][rows[i]["id"]] = {"reference_id":list(profile.rows)[j], "basis":"lean-proof"}
    declarations_by_id = {s["id"]:s for s in declarations}
    domains = {local: {"reference": ref, "kind": profile.symbols[ref][2],
                       "declared_sort": declarations_by_id[local]["sort"],
                       "required_sort": profile.symbols[ref][3]}
               for local,ref in mapping.items()}
    for local,domain in domains.items():
        axis = declarations_by_id[local].get("target_axis")
        if axis is not None:
            domain.update(declared_target_axis=axis, reference_target_axis=trace["axes"][axis])
        vector_axis=declarations_by_id[local].get("vector_axis")
        if vector_axis is not None:
            domain.update(declared_vector_axis=vector_axis, reference_vector_axis=trace["axes"][vector_axis])
        argument_axes=declarations_by_id[local].get("argument_axes")
        if argument_axes is not None:
            domain.update(declared_argument_axes=argument_axes,
                          reference_argument_axes=[trace["axes"][a] for a in argument_axes])
    row_pass = len(selected) == len(rows) == len(profile.rows)
    if row_pass and whole=="equivalent":
        conflicts = [i for i,j in selected.items() if labels[i] is not None and labels[i]!=j]
        if conflicts:
            issues = [mapping_feedback.item("formulas", rows[i]["id"], f"/formulas/{i}/meaning", rows[i]["meaning"],
                      "annotation-conflict", "整模与公式都已证明等价，此行文字指向了另一条要求。",
                      "请核对该行已有表达式的业务要求，可仅修改文字后重新提交。") for i in conflicts]
            feedback = {"action":"revise_mapping_text","structural_review_required":False,
                        "summary":"公式与其文字说明的配对不一致。","issues":issues}
            return dict(receipt, stage="mapping-unresolved", whole=whole, submission_feedback=feedback,
                        source_formulas=details, input_conditions=inputs, declaration_domains=domains)
    verdict = ("correct" if whole=="equivalent" and row_pass else "not-passed" if whole=="different" or
               any(v["status"]=="different" for v in [*details.values(),*inputs.values()]) else "unknown")
    reformulation = {"criterion":"Reformulation.Obligations", "whole":whole,
                     "certified_obligations":["sense","domains","forward","backward"] if whole=="equivalent" else []}
    if profile.coordinate_certificate:
        reformulation.update(coordinate_model=profile.coordinate_model,
                             coordinate_certificate=profile.coordinate_certificate)
    return dict(receipt, stage="lean", strict_result=verdict, whole=whole, source_formulas=details, input_conditions=inputs,
                declaration_domains=domains,
                unpaired=[row["id"] for i,row in enumerate(rows) if i not in selected],
                lean={"reformulation":reformulation})
