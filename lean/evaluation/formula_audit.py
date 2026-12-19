"""Source formulas for the five AST pilots, with independent Lean findings per conjunct."""
import re
from itertools import islice

from whole_support import audit, run_lean

# A top-level conjunction in a published domain is split by variable family.
# Locations index the pinned mathematical_model.tex. A vector row retains its quantifiers.
FORMULAS = {
    "P0029": [
        ("1a", "objective", 21, "最小化开箱与分配总费用"),
        ("1b", "activation", 28, "分配货物要求开箱"),
        ("1c", "assignment", 34, "每件货恰好分配一次"),
        ("1d", "capacityRule", 40, "逐箱、逐场景的 Big-M 容量约束"),
        ("1e", "risk", 48, "逐箱的概率下限"),
        ("1f.x", "integrality", 54, "开箱变量为二元"),
        ("1f.y", "integrality", 54, "分配变量为二元"),
        ("1f.z", "integrality", 54, "场景标记为二元"),
    ],
    "P0060": [
        ("25a", "objective", 57, "最小化总目标"),
        ("25b", "balance", 64, "加权资源平衡"),
        ("25c", "assessment", 66, "每个情景、每条有效记录的评估下界"),
        ("25d-1", "amountDomain", 74, "分配数量非负"),
        ("25d-2", "riskDomain", 77, "风险额度非负"),
    ],
    "P0099": [
        ("BP4-Obj", "objective", 40, "最大化正确标签权重"),
        ("BP4-a", "positiveRule", 46, "正样本的规则接纳上界"),
        ("BP4-b", "negativeRule", 52, "负样本的规则接纳下界"),
        ("BP4-c", "positiveLabel", 58, "正样本标签上界"),
        ("BP4-d", "negativeLabel", 64, "负样本标签联结"),
        ("BP4-e", "cardinality", 70, "每条规则选择的特征数上限"),
        ("BP4-f", "strengthening", 76, "负样本标签加强约束"),
        ("BP4-g.y", "labelDomain", 82, "预测标签为二元"),
        ("BP4-g.t", "acceptDomain", 82, "规则接纳变量为二元"),
        ("BP4-g.s", "ruleDomain", 82, "规则特征选择为二元"),
    ],
    "P0432": [
        ("objective", "objective", 27, "最小化措施成本"),
        ("1", "coverage", 29, "每个组件的贡献覆盖"),
        ("2", "recognition", 30, "场景认可要求组件认可"),
        ("3", "probability", 31, "场景认可的概率下限"),
        ("4.x", "integrality", 32, "措施选择为二元"),
        ("4.v", "integrality", 32, "组件认可为二元"),
        ("4.z", "integrality", 32, "场景认可为二元"),
    ],
    "P0433": [
        ("objective", "objective", 24, "最小化所选路线总费用"),
        ("service", "service", 27, "每个客户恰好服务一次"),
        ("route-domain", "integrality", 29, "每条路线的选择为二元"),
    ],
}

# Order here follows the conjuncts in the referee's pinned accepts field only.
INPUTS = {
    "P0029": ["Big-M 有效性声明", "货物尺寸非负", "箱容量非负", "场景概率非负",
              "场景概率和为一", "风险参数下界", "风险参数上界"],
    "P0060": ["配置类别非空", "情景集合非空", "每个情景有有效记录"],
    "P0099": ["样本权重非负", "输入特征出现记录为二元"],
    "P0432": ["场景概率非负", "场景概率和为一", "风险参数下界", "风险参数严格上界",
              "每个保留场景有非零需求"],
    "P0433": ["给定的路径覆盖记录为二元"],
}


# The checked join theorems tie these named fragments back to the pinned Reference.model.
REFERENCE_PARTS = {
    ("P0029","integrality"): ["∀ j, binary (x.opened j)", "∀ i j, binary (x.assigned i j)",
                              "∀ j s, binary (x.marked j s)"],
    ("P0432","integrality"): ["∀ i, binary (x.chosen i)", "∀ j, binary (x.covered j)",
                              "∀ s, binary (x.met s)"],
    ("P0029","accepts"): ["d.validM", "∀ i s, 0 ≤ d.size i s", "∀ j, 0 ≤ d.capacity j",
                          "∀ s, 0 ≤ d.prob s", "sum p.s d.prob = 1", "0 ≤ d.epsilon", "d.epsilon ≤ 1"],
    ("P0432","accepts"): ["∀ s, 0 ≤ d.prob s", "sum p.s d.prob = 1", "0 ≤ d.epsilon",
                          "d.epsilon < 1", "∀ s, ∃ j, d.demand j s = true"],
    ("P0060","accepts"): ["∃ _ : Fin p.n, True", "∃ _ : Fin p.s, True", "∀ s, ∃ k, d.active s k = true"],
    ("P0099","accepts"): ["∀ n, 0 ≤ d.weight n", "∀ n j, binary (d.present n j)"],
}


def proof_batches(entries, size=24):
    """Batch generated declarations without limiting the number of proofs attempted."""
    entries = iter(entries)
    while batch := dict(islice(entries, size)):
        yield batch


def pair_checks(pid, field, reference_count, candidates, aligned):
    bind = "(p : Parameter) (d : Data p)"
    args = "p d"
    leaf_args = "d"
    point = "Probe.p Probe.d"
    if field != "accepts":
        bind += " (x : Decision p)"
        args += " x"
        leaf_args += " x"
        point += " Probe.x"
    code, joins = [], []
    transport = ", Align.toSubmittedData, Align.toSubmittedDecision" if aligned else ""
    submitted = ", Submission.model" if aligned else ""
    refs = REFERENCE_PARTS[pid,field]
    if len(refs) != reference_count:
        raise ValueError(f"Wrong number of named reference fragments in {pid}/{field}")
    for side, model, parts in [("r", "Reference", refs), ("c", "Candidate", [c for _,c in candidates])]:
        body = f"({model}.model p).{field} {leaf_args}"
        terms = []
        for i, part in enumerate(parts):
            name = f"{side}_{field}_{i}"
            if side == "r":
                code.append(f"def {name} {bind} : Prop := {part}")
            else:
                expression = f"ModelAST.eval p.num {part}"
                lets = "let d := Align.toSubmittedData p d; " if aligned else ""
                if aligned and field != "accepts":
                    lets += "let x := Align.toSubmittedDecision p x; "
                code.append(f"def {name} {bind} : Prop := {lets}{expression}")
            terms.append(f"{name} {args}")
        join = f"join_{side}_{field}"
        code.extend([f"theorem {join} {bind} : ({body}) ↔ (" + " ∧ ".join(terms) + ") := by",
                     "  first | rfl | solve | simp [" + ", ".join(t.split()[0] for t in terms) +
                     f", Reference.model, Candidate.model{submitted}, ModelAST.eval{transport}, and_assoc]"])
        joins.append(join)
    def make_check(i, j):
        name = f"part_{field}_{i}_{j}"
        ref, cand = f"r_{field}_{i}", f"c_{field}_{j}"
        test = [f"def {name} : Finding (∀ {bind}, {ref} {args} ↔ {cand} {args}) := by",
                "  first", "  | apply Finding.equivalent", "    intros", "    first | rfl | exact forall_comm | solve | simp ["
                + f"{ref}, {cand}, ModelAST.eval{transport}, and_assoc, and_comm, and_left_comm]"]
        points = [point]
        if pid == "P0029" and field == "integrality":
            points += ["Probe.p Probe.d { Probe.x with marked := fun _ _ => (2 : Int) }",
                       "Probe.p Probe.d { Probe.x with opened := fun _ => (2 : Int) }",
                       "Probe.p Probe.d { Probe.x with assigned := fun _ _ => (2 : Int) }"]
        for at in points:
            test += ["  | apply Finding.different", "    intro h",
                     f"    have clash := h {at}",
                     f"    simp only [{ref}, {cand}, ModelAST.eval{transport}, Probe.p, Probe.d, Probe.x, Pilot.binary] at clash "
                     "<;> revert clash <;> decide"]
        test.append("  | exact .unknown")
        return name, "\n".join(test)
    return code, make_check, joins


def match_equivalent(matrix):
    """One candidate conjunct can discharge at most one source formula."""
    owner = {}
    def augment(row, seen):
        for col, tag in enumerate(matrix[row]):
            if tag != "equivalent" or col in seen:
                continue
            seen.add(col)
            if col not in owner or augment(owner[col], seen):
                owner[col] = row
                return True
        return False
    for row in range(len(matrix)):
        augment(row, set())
    return {row: col for col, row in owner.items()}


def run_part_checks(lean, build, commands, proofs, joins=(), module=None):
    source = "\n".join([*commands, *proofs.values(),
                        *(f"#print axioms {name}" for name in [*proofs, *joins]),
                        *(f"#reduce {name}.status" for name in proofs)])
    if module:
        path = build / (module + ".lean")
        path.write_bytes(source.encode("utf-8"))
        out = run_lean(lean, build, ["-o", module + ".olean", path.name])
    else:
        out = run_lean(lean, build, ["--stdin"], source)
    audit(out, [*proofs, *joins])
    tags = re.findall(r"^(?:Pilot\.)?Status\.(equivalent|different|unknown)\s*$", out, re.M)
    if len(tags) != len(proofs):
        raise ValueError("Incomplete Lean formula verdicts")
    return dict(zip(proofs, tags))


def check(pid, submitted_parts, rows, lean, build, aligned):
    entries = FORMULAS[pid]
    if {e[1] for e in entries} != set(rows) - {"accepts", "extra", "sense"}:
        raise ValueError(f"{pid}: missing source formula or unmapped model field")
    formulas = {key: {"field":field, "tex_line":line, "description":description}
                for key, field, line, description in entries}
    inputs = {f"input-{i + 1}":{"field":"accepts", "description":s}
              for i,s in enumerate(INPUTS[pid])}
    groups = {}
    for entry in [*formulas.values(), *inputs.values()]:
        groups.setdefault(entry["field"], []).append(entry)
    commands = ["import Candidate", "import Probe", "open Contract Pilot",
                "set_option linter.unusedVariables false"]
    if pid == "P0411":
        commands += ["set_option linter.unreachableTactic false", "set_option linter.unnecessarySeqFocus false"]
    direct, joins, groups_to_check = {}, [], []
    for field, items in groups.items():
        if field == "objective":
            values = (rows["objective"], rows["sense"])
            status = ("different" if "different" in values else
                      "equivalent" if values == ("equivalent", "equivalent") else "unknown")
            items[0].update(status=status, proofs=["check_objective", "check_sense"])
            continue
        if len(items) == 1:
            items[0].update(status=rows[field], proof=f"check_{field}")
            continue
        pieces = submitted_parts[field]
        code, make_check, coverage = pair_checks(pid, field, len(items), pieces, aligned)
        commands += code
        joins.extend(coverage)
        ids = [[f"part_{field}_{i}_{j}" for j in range(len(pieces))] for i in range(len(items))]
        for i in range(min(len(items), len(pieces))):
            name, proof = make_check(i, i)
            direct[name] = proof
        groups_to_check.append((field, items, pieces, ids, make_check))
    if groups_to_check:
        # Try corresponding positions with Lean before searching for a permutation.
        measured = run_part_checks(lean, build, commands, direct, joins, module="DirectParts")
        fallback_header = ["import DirectParts", "open Contract Pilot"]
        for field, items, pieces, ids, make_check in groups_to_check:
            def check_pending(row_indices):
                pending = (make_check(i, j) for i in row_indices for j, name in enumerate(ids[i])
                           if name not in measured)
                for batch in proof_batches(pending):
                    measured.update(run_part_checks(lean, build, fallback_header, batch))

            check_pending(i for i, row in enumerate(ids) if i >= len(row) or measured[row[i]] != "equivalent")
            table = [[measured.get(name) for name in row] for row in ids]
            matching = match_equivalent(table)
            # An unresolved row can compete for an already occupied candidate slot.
            # Only in that case look for alternative matches for the earlier rows.
            if any(i not in matching and "equivalent" in row for i, row in enumerate(table)):
                check_pending(range(len(ids)))
                table = [[measured[name] for name in row] for row in ids]
                matching = match_equivalent(table)
            for i, item in enumerate(items):
                item["lean_comparisons"] = sum(name in measured for name in ids[i])
                if i in matching:
                    col = matching[i]
                    item.update(status="equivalent", proof=ids[i][col], candidate_path=[field, *pieces[col][0]])
                elif all(tag == "different" for tag in table[i]):
                    item.update(status="different", proofs=ids[i],
                                reason="Lean refuted equality with every submitted conjunct in this field")
                else:
                    item.update(status="unknown", reason="No distinct submitted conjunct has a proven match")
    return {"source_formulas":formulas, "input_conditions":inputs}
