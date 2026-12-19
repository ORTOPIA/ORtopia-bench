"""Verify the explicit IV-04 policies from frozen files and generate the delivery index."""
import argparse
import json
import math
from pathlib import Path
from statistics import fmean, stdev

import numpy as np

from run_explicit import CASE_IDS, OUTPUTS, digest, imports_from, load_policy, read, write


PROGRAMS = ("run_explicit.py", "proposal.py", "policy_fit.py", "policy_matrix.py", "table_events.py",
            "audit_events.py", "summarize_explicit.py")
CASE_FILES = (*OUTPUTS, "audit.json", "runtime.json")
THRESHOLDS = {"small": 100, "medium": 10_000, "large": 1_000_000}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def close(a, b):
    return math.isclose(a, b, rel_tol=1e-10, abs_tol=1e-8)


def verify_selection(instance, solution, current):
    from solver import seed_sequence

    tuning = solution["tuning"]
    counts = {"staff_screen":32,"table_screen":24,"table_select":96}
    stages = {k:"explicit-improve-v2-"+k.replace("_","-") for k in counts}
    require(tuning["path_counts"]==counts and tuning["stages"]==stages,"Unexpected search design")
    panels = {k:seed_sequence(instance,stages[k],n) for k,n in counts.items()}
    require(solution["search_seeds"]==panels["staff_screen"]+panels["table_screen"] and
            solution["selection_seeds"]==panels["table_select"] and
            current["seeds"]==seed_sequence(instance,"explicit-heldout-v2",384),"Incorrect registered seeds")
    price = instance["parameters"]["c"]
    for name in counts:
        rows = tuning[name]
        require(rows and rows==sorted(rows,key=lambda row:row["score"]),"Search rows missing or out of order")
        for r in [*rows,tuning["prior_priority_baseline"][name]]:
            staff = r["staffing"]
            require(len(staff)==len(price) and all(math.isfinite(x) and x>=0 for x in staff) and
                    close(r["personnel_cost"],sum(a*b for a,b in zip(price,staff))) and
                    close(r["score"],.15*r["counted_cost"]+.85*r["compensator_cost"]),"Candidate score mismatch")
    final=tuning["table_select"]
    screen=tuning["table_screen"]
    def key(r):
        return (r["table_id"],r["variant"],r["reserve_fraction"],tuple(r["staffing"]))
    require({r["variant"] for r in screen}=={"marginal","pressure"} and
            all(0<r["reserve_fraction"]<=1 for r in screen) and
            len({key(r) for r in final})==len(final) and {key(r) for r in final}<={key(r) for r in screen},
            "Final candidate lacks a recorded screening decision")
    chosen=tuning["selected"]
    require(chosen==final[0] and close(tuning["estimated_difference_on_selection"],
            chosen["score"]-tuning["prior_priority_baseline"]["table_select"]["score"]),
            "Selected candidate differs from least estimated cost on the selection paths")
    return chosen


def verify_case(root, source, entry, program_hashes):
    from audit_events import audit as verify_events
    from policy_matrix import verify_matrix
    from policy_fit import reward_ticks

    case_id = entry["id"]
    folder = root / "cases" / case_id
    source_folder = source / "cases" / case_id
    files = {name: digest(folder / name) for name in CASE_FILES}
    original_input = digest(source_folder / "instance.json")
    require(entry["file"] == f"cases/{case_id}/instance.json" and
            files["instance.json"] == original_input == entry["sha256"], "Regenerated input mismatch")
    instance, solution, checks, runtime = (read(folder / name) for name in
                                              ("instance.json", "solution.json", "audit.json", "runtime.json"))
    require(instance["case_id"] == solution["case_id"] == case_id, "Mixed case identity")
    registered_files = {name: files[name] for name in OUTPUTS}
    require(checks["bindings"] == runtime["files"] == registered_files, "Result hash mismatch")
    require(checks["verifier_sha256"] == program_hashes["audit_events.py"] and
            checks["matrix_verifier_sha256"] == program_hashes["policy_matrix.py"], "Audit code mismatch")
    model_bindings = {k:program_hashes[k] for k in ("run_explicit.py","proposal.py","policy_fit.py","policy_matrix.py","table_events.py")}
    model_bindings.update(input=original_input, prior_policy=digest(source_folder / "solution.json"),
                          prior_verification=digest(source_folder / "source_verification.json"),
                          source_engine=digest(source / "solver.py"))
    require(runtime["binding"] == model_bindings, "Current inputs or producing code differ from solve receipt")
    attempts = runtime["attempts"]
    prior, elapsed, total, cap = (runtime[k] for k in ("prior_s","new_cumulative_s","total_s","cap_s"))
    require("active" not in runtime and attempts and attempts[-1].get("success") is True and
            all(math.isfinite(a["seconds"]) and a["seconds"] >= 0 for a in attempts) and
            0 <= prior <= total <= cap == 3600 and close(sum(a["seconds"] for a in attempts), elapsed) and
            close(prior + elapsed, total), "Invalid cumulative solve-time receipt")
    source_time = read(source_folder / "original_solve_budget.json")
    require("active" not in source_time and prior >= source_time["cumulative_seconds"], "Previous solve unaccounted")

    table = load_policy(folder)
    require(np.array_equal(table["reward_ticks"],reward_ticks(instance,table["class_caps"],table["variant"])),
            "Certificate objective differs from the selected instance-based fitting rule")
    matrix = verify_matrix(folder, instance, table)
    require(matrix == checks["matrix"], "Recomputed packing certificate differs from audit")
    target = THRESHOLDS[case_id.split("_")[0]]
    require(matrix["target"] == target and
            min(matrix[k] for k in ("effective_variables","constraints","nonredundant_constraints")) >= target and
            matrix["local_step_certified"] is True, "Effective LP size or optimum certificate missing")
    prior_solution = read(source_folder / "solution.json")
    event = verify_events(instance, table, solution["residual_priority"], solution, prior_solution)
    require(event == checks["event"] and event["verified"] is True, "Independent source-event replay mismatch")
    held = solution["heldout"]
    current, baseline = held["table"]["evaluation"], held["baseline"]["evaluation"]
    previous_policy = prior_solution["policy"]
    require(held["baseline"]["staffing"] == previous_policy["staffing"] and
            held["baseline"]["priority"] == previous_policy["priority"] == solution["residual_priority"] and
            solution["staffing"] == table["staffing"].tolist(), "Stored policy/evaluation mismatch")
    require(current["paths"] == baseline["paths"] == len(current["seeds"]) == 384 and
            baseline["seeds"] == current["seeds"] and len(current["abandonment_costs"]) == 384 and
            len(baseline["abandonment_costs"]) == 384, "Unpaired evaluation paths")
    differences = [a - b + current["personnel_cost"] - baseline["personnel_cost"]
                   for a,b in zip(current["abandonment_costs"],baseline["abandonment_costs"])]
    require(close(fmean(differences),held["paired_mean_difference"]) and
            close(stdev(differences)/math.sqrt(384),held["paired_standard_error"]) and
            close(baseline["mean_cost"],baseline["personnel_cost"]+fmean(baseline["abandonment_costs"])),
            "Policy comparison differs from raw path costs")
    search = set(solution["search_seeds"])
    selection = set(solution["selection_seeds"])
    heldout = set(current["seeds"])
    historical = set(prior_solution["search"]["training_seeds"] + prior_solution["search"]["selection_seeds"] +
                     prior_solution["evaluation"]["seeds"])
    require(search and selection and len(search)==len(solution["search_seeds"]) and
            len(selection)==len(solution["selection_seeds"]) and not search.intersection(selection|heldout|historical) and
            not selection.intersection(heldout|historical) and not (heldout&historical), "Overlapping policy evaluation seeds")
    chosen = verify_selection(instance,solution,current)
    fraction = solution["reserve_fraction"]
    require(chosen["variant"] == solution["selected_variant"] == table["variant"] and
            chosen["staffing"] == solution["staffing"] == table["staffing"].tolist() and
            chosen["reserve_fraction"] == fraction == table["reserve_fraction"] and 0 < fraction <= 1,
            "Deployed table differs from frozen selected candidate")
    visits = held["table"]["visits"]
    require(0 < visits["distinct_rows"] <= matrix["buckets"] and
            0 < visits["nonzero_table_lookups"] <= visits["table_lookups"] <= visits["total_decision_intervals"] and
            0 < visits["different_from_priority_lookups"] <= visits["table_lookups"] and
            0 < visits["table_time_fraction"] <= 1.000000001, "Policy lookup statistics invalid")
    source_cert = read(source_folder / "source_verification.json")["deterministic_bounds"]
    bounds = {k:v for k,v in source_cert.items() if k.startswith("optimal_population_cost_")}
    lower, upper = bounds["optimal_population_cost_lower"], bounds["optimal_population_cost_upper"]
    require(solution["source_bounds"] == bounds and math.isfinite(lower) and math.isfinite(upper) and lower <= upper
            and solution["global_optimality_proved"] is False, "Source optimum status or bounds mismatch")
    return dict(case_id=case_id, files=files, target=target, variables=matrix["effective_variables"],
                constraints=matrix["constraints"],nonredundant_constraints=matrix["nonredundant_constraints"],
                dispatch_buckets=matrix["buckets"], observed_buckets=visits["distinct_rows"],
                table_time_fraction=visits["table_time_fraction"],
                different_from_priority_lookups=visits["different_from_priority_lookups"],
                candidate=chosen["variant"],reserve_fraction=fraction,search_paths=len(search),
                selection_paths=len(selection),evaluation_paths=384, independent_replays=len(event["independent_replays"]),
                policy_cost=event["policy_cost"],policy_cost_99pct_ci=event["policy_cost_99pct_ci"],
                baseline_cost=baseline["mean_cost"],paired_mean_difference=held["paired_mean_difference"],
                paired_standard_error=held["paired_standard_error"],
                smaller_heldout_mean=("explicit_table" if held["paired_mean_difference"]<0 else
                                      "prior_priority" if held["paired_mean_difference"]>0 else "tie"),
                original_optimum_lower=lower, original_optimum_upper=upper,global_optimality_proved=False,
                new_solve_seconds=elapsed,cumulative_solve_seconds=total,cap_seconds=cap)


def render(rows):
    lines = [
        "# IV-04 呼叫中心人员配置与动态派工", "",
        "10 个实例均已重新生成。每例筛选人员配置、派工权重和预留比例，再在同一组原模型轨迹上选择策略，"
        "并用另外 384 条轨迹估计该策略的期望成本。成本由人员配置费用和放弃服务的损失组成。", "",
        "求解器按各类顾客的实际在场人数查询派工表，在每次到达、完成服务或放弃服务后再次分配。"
        "表中的预分配受顾客人数与技能组人员容量限制，剩余能力按既有优先顺序分配。"
        "两种权重分别来自边际服务收益和队列压力。预留比例控制实际执行的表内派工份额。", "",
        "下表的变量与约束属于有限派工策略优化问题。每个变量对应一个人口分组中的一项派工决策。"
        "约束总数只计人数和容量约束。逐例核验检查稀疏矩阵、原始与对偶可行性、互补松弛、"
        "可单独影响可行域的约束数，以及原随机模型中的事件和费用。"
        "原连续时间模型接受这些策略的可行参考解。每例的派工权重子问题已证明最优，原模型的全局最优性仍待证明。", "",
        "| 实例 | 派工变量 | 约束总数 | 单独有效约束 | 派工表成本估计 | 该策略均值的 99% 区间 | 原优先策略成本 | 成本差（表减原） | 本次累计求解秒数 | 含历史求解秒数 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        lo,hi=r["policy_cost_99pct_ci"]
        name=r["case_id"]
        lines.append(f"| [{name}](cases/{name}/solution.json) | {r['variables']:,} | {r['constraints']:,} | "
                     f"{r['nonredundant_constraints']:,} | {r['policy_cost']:,.3f} | [{lo:,.3f}, {hi:,.3f}] | "
                     f"{r['baseline_cost']:,.3f} | {r['paired_mean_difference']:+,.3f} | "
                     f"{r['new_solve_seconds']:.2f} | {r['cumulative_solve_seconds']:.2f} |")
    more_costly=[r["case_id"] for r in rows if r["paired_mean_difference"]>0]
    if more_costly:
        lines += ["","以下实例的原优先策略在配对评估中费用更低，可直接采用相应 solution.json 的 "
                  "heldout.baseline 所存人员配置和优先顺序："+"、".join(more_costly)+"。"]
    lines.extend(["", "逐例均值来自同一组留出轨迹，配对差异的标准误见结果索引。"
                  "各实例累计求解上限均为 3,600 秒。索引同时给出原问题最优值的确定性上下界及核验文件的 SHA-256。[结果索引](explicit_delivery.json)", "",
                  "批处理入口负责实例重建、策略选择、原过程评估和逐例限时。[运行代码](run_explicit.py)  "
                  "[策略拟合](policy_fit.py)  [稀疏矩阵验证](policy_matrix.py)  [独立事件回放](audit_events.py)",""])
    return "\n".join(lines)


def summarize(root, source):
    root, source = Path(root).resolve(), Path(source).resolve()
    imports_from(source)
    manifest_path = root / "instances_manifest.json"
    code_home = Path(__file__).resolve().parent
    program_hashes = {name:digest(code_home / name) for name in PROGRAMS}
    missing = {case_id:[f for f in CASE_FILES if not (root/"cases"/case_id/f).is_file()] for case_id in CASE_IDS}
    missing = {k:v for k,v in missing.items() if v}
    if not manifest_path.is_file():
        missing["root"] = ["instances_manifest.json"]
    pending = dict(paper="IV-04",status="pending",expected_cases=len(CASE_IDS),missing=missing)
    if missing:
        write(root/"explicit_delivery.json",pending)
        return pending
    try:
        manifest = read(manifest_path)
        require(manifest == read(source/"instances_manifest.json"),"Source manifest changed")
        require([e["id"] for e in manifest["instances"]] == CASE_IDS, "Expected 3 small, 4 medium and 3 large cases")
        require(manifest["generator_sha256"] == digest(source/"generator.py"), "Source instance generator mismatch")
        rows=[]
        for entry in manifest["instances"]:
            try:
                rows.append(verify_case(root,source,entry,program_hashes))
            except Exception as exc:
                raise ValueError(f"{entry['id']}: {exc}") from exc
    except Exception as exc:
        pending.update(status="verification_failed",error=str(exc))
        write(root/"explicit_delivery.json",pending)
        raise
    readme=root/"README.md"
    tmp=readme.with_suffix(".md.tmp")
    tmp.write_text(render(rows),encoding="utf-8")
    tmp.replace(readme)
    root_files=dict(program_hashes)
    root_files.update({p.name:digest(p) for p in (manifest_path,readme)})
    report=dict(paper="IV-04", status="verified", expected_cases=len(CASE_IDS),verified_cases=len(rows),
                global_optima_proved=0,source_model_sha256=manifest["source_model_sha256"],
                thresholds=THRESHOLDS,files=root_files,cases=rows)
    write(root/"explicit_delivery.json",report)
    return report


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,required=True)
    parser.add_argument("--out",type=Path,default=Path(__file__).resolve().parent)
    args=parser.parse_args()
    result=summarize(args.out,args.source)
    print(json.dumps({k:v for k,v in result.items() if k in ("status","verified_cases","missing")},ensure_ascii=False))
    raise SystemExit(0 if result["status"]=="verified" else 1)
