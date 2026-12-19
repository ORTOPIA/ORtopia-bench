"""Validate every original-model receipt and generate the source acceptance index."""
import json
import math
from fractions import Fraction
from pathlib import Path
from run_original import CASES,LIMIT,HERE,digest,read,write
from continuous_bound import verify as verify_bound
from verify import verify as verify_policy


def require(ok,message):
    if not ok: raise ValueError(message)


def summarize(root):
    root=Path(root)
    manifest=read(root/"instances_manifest.json")
    src_files=("generator.py","solver.py","continuous_bound.py","verify.py","analytic.py","run_original.py","summarize.py")
    programs={name:digest(HERE/name) for name in src_files}
    require(programs["generator.py"]==manifest["generator_sha256"],"Input generator changed")
    required={r["id"]:r for r in manifest["instances"]}
    require(set(required)==set(CASES),"Bad instance set")
    out=[]
    for label in CASES:
        case=root/"cases"/label
        instance=read(case/"instance.json");sol=read(case/"solution.json")
        c=read(case/"continuous_lower.json");budget=read(case/"original_solve_budget.json")
        require(digest(case/"instance.json")==required[label]["sha256"]==budget["binding"]["input"],"Input hash")
        require(budget["binding"]["solver"]==programs["solver.py"] and budget["binding"]["bound"]==programs["continuous_bound.py"],"Source binding")
        require(all(digest(case/k)==h for k,h in budget["files"].items()),"Solver output changed")
        sec=budget["old_edition_seconds"]+budget["setup_trials_reserved_seconds"]+sum(a["seconds"] for a in budget["attempts"])
        require(0<sec<=LIMIT and abs(sec-budget["cumulative_seconds"])<1e-6 and "active" not in budget,"Solve budget")
        check=verify_policy(instance,sol)
        require(check["passed"] and not check["full_model_global_optimum_proved"],"Policy validation")
        # Terminal zero and nonnegativity are required by integration by parts.
        require(all(all(v==0 for v in layer[-1]) and all(type(v) is int and v>=0 for row in layer for v in row)
                    for layer in c["price_ticks"]),"Invalid dual terminal value")
        lower=max(math.nextafter(float(verify_bound(instance,c)),-math.inf),check["deterministic_bounds"]["optimal_population_cost_lower"])
        upper=check["deterministic_bounds"]["optimal_population_cost_upper"]
        require(0<=lower<=upper,"Invalid original-model interval")
        scale=instance["scale_certificate"]
        states=math.prod(b-a+1 for a,b in scale["population_ranges_inclusive"])
        dimensions=[states*instance["parameters"][p] for p in ("ell","r")]
        require(states==scale["distinct_reachable_populations"] and dimensions==[scale["independently_selectable_activity_coordinates"],
                scale["distinct_pool_capacity_inequalities"]] and min(dimensions)>=scale["target_per_family"],"Source domain size")
        write(case/"source_verification.json",check)
        files={n: digest(case/n) for n in ("instance.json","solution.json","continuous_lower.json","source_verification.json","original_solve_budget.json")}
        out.append(dict(id=label,case=f"cases/{label}",expected_policy_cost_estimate=sol["value"],
                        ci99_policy=check["policy_cost_99pct_confidence_interval"],
                        global_lower_bound=lower,global_upper_bound_idle_policy=upper,
                        original_model_verified=True,global_optimality_proved=False,
                        independent_evaluation_paths=check["held_out_paths"],independent_replays=len(check["independent_rng_replays"]),
                        domain_coordinates_lower_bound=dimensions[0],domain_pool_rows_lower_bound=dimensions[1],
                        solve_seconds_new=sum(a["seconds"] for a in budget["attempts"]),
                        cumulative_budget_seconds=sec,files=files))
    report=dict(paper="IV-04",source_model_sha256=manifest["source_model_sha256"],program_sha256=programs,
                scope="original continuous-time population problem (1)-(8), known input law",
                old_population_approximation="historical finite midpoint fluid model",
                new_cases=len(out),verified_original_policies=len(out),global_optima_proved=0,
                solver="policy search on the original event process plus held-out evaluation and continuous-time global lower bounds",instances=out)
    write(root/"source_delivery.json",report)
    docs=["# IV-04 呼叫中心排班 · 连续时间原模型","",
          "10 个实例均已按论文式（1）至（8）重新生成和求解，得到 10 份原模型可实施策略。每份策略另用 384 条留出轨迹估计期望成本，10 例均未证明全局最优。",
          "", "[实例生成器](generator.py) · [原模型求解代码](solver.py) · [批跑入口](run_original.py) · [独立校验器](verify.py) · [全局下界](continuous_bound.py) · [验收索引](source_delivery.json) · [公式对照](模型与代码对照.md)",
          "", "目标为整段排班成本加期望弃呼罚金。每行的 99% 置信区间针对该行固定策略的期望成本。全局下界和零排班上界均是原问题的确定性界。人员数量与调度量按原式允许取非负实数。","",
          "| 实例 | 候选排班期望成本估计 | 策略成本 99% 区间 | 原问题全局下界 | 零排班上界 | 本版求解 / 累计预算（秒） | 文件 |",
          "|---|---:|---:|---:|---:|---:|---|"]
    for r in out:
        f=r["case"];ci=r["ci99_policy"]
        docs.append(f"| {r['id']} | {r['expected_policy_cost_estimate']:.3f} | [{ci[0]:.3f}, {ci[1]:.3f}] | {math.floor(r['global_lower_bound']*1000)/1000:.3f} | {math.ceil(r['global_upper_bound_idle_policy']*1000)/1000:.3f} | {r['solve_seconds_new']:.2f} / {r['cumulative_budget_seconds']:.2f} | [输入]({f}/instance.json) · [排班和调度]({f}/solution.json) · [核验]({f}/source_verification.json) · [全局下界证书]({f}/continuous_lower.json) |")
    docs+=["","原模型在连续时间上优化允许的策略，状态人数没有预设上限。生成器用正概率可达的人数组合证明控制域的规模。下表给出一个固定时刻就能出现的不同状态所对应的控制和约束下界。程序通过事件驱动模拟访问状态，并未显式组装这些行列。","",
           "| 档位 | 实例数 | 可独立选择的调度坐标至少 | 不同状态下的人员池容量条件至少 |","|---|---:|---:|---:|"]
    for tag in ("small","medium","large"):
        group=[r for r in out if r['id'].startswith(tag)]
        docs.append(f"| {tag} | {len(group)} | {min(r['domain_coordinates_lower_bound'] for r in group):,} | {min(r['domain_pool_rows_lower_bound'] for r in group):,} |")
    docs+=["","累计预算沿用同名实例在旧版的耗时，并计入本版求解及下界计算。独立复算、生成和重新生成校验另计。"]
    (root/"README.md").write_text("\n".join(docs)+"\n",encoding="utf8")
    print("Original model:",len(out),"verified policies. Largest cumulative budget:",max(r["cumulative_budget_seconds"] for r in out))


if __name__=="__main__":
    summarize(HERE)

