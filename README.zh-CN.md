# ORtopia-bench

[English](README.md) · **简体中文** · [ORtopia 数据集官网](https://ortopia.ai/dataset/?lang=zh)

ORtopia-bench 是面向大语言模型的运筹优化评测数据集，收录了来自 14 本学术期刊的 **250 道题**，覆盖 **14 个应用领域**。每题配有小、中、大三种规模的实例各 1 个，以及 1 个基于真实运营数据构建的实例，共 **1,000 个实例**。

每道题都提供中英文题面、参考数学模型、求解代码和可行性检查器。求解结果包括最优解、参考解或目标值上下界，具体取决于实例。

ORtopia-bench 还收录了两类传统数学规划求解器通常无法直接完整求解的问题。第一类问题的数学结构十分复杂，通常无法在保留原问题数学本质的前提下，将其完整地转化为 Gurobi 能够直接处理的模型。对于第二类问题，即使在理论上，也不存在一种通用算法能保证在有限时间内精确求解该类问题的所有实例。

## 如何评测

### 1. 用 Lean 检查数学模型是否为有效重构

[下载 250 题 Lean 评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Lean.zip) · [安装与使用](lean/README.zh-CN.md) · [AST 语法](lean/whole/WHOLE_AST.md) · [逐题评测范围](lean/whole/readiness.json)

让 LLM 读取**无符号题面**，把建立的数学模型表示成 JSON 抽象语法树（AST）。用 [lean/evaluate.py](lean/evaluate.py) 按题号读取模型并调用 Lean。检查只需要题号和模型 AST，无需实例数据、求解代码或最优解。

[Lean 中的等价定义](lean/lean_equivalence/ModelJudge.lean)要求两个模型的优化方向、合法输入域一致，并且对任意合法输入，一方能实现的每一组业务决策和目标值，另一方也能实现。允许引入辅助变量，只要投影后的业务决策和对应目标值保持一致。

**先运行一次 Lean 自测。** 按[安装说明](lean/README.zh-CN.md)配置 Python 3.10 及以上版本、Lean 4.8.0 和 mathlib v4.8.0。在解压后的根目录运行以下命令，检查[随附的 P0543 模型](lean/whole/examples/P0543.json)。

```bash
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json
```

回执应包含 `"stage": "lean"` 和 `"whole": "equivalent"`。加上 `--validate-only` 只检查格式，无法确认模型等价。

**检查自己的模型。** 以下两条命令分别导出单题和全量输入。全量导出需要新目录。

```bash
python3 lean/evaluate.py P0543 --input --lang zh --out input.json
python3 lean/evaluate.py --export-all inputs --lang zh
```

让 LLM 根据 `statement` 建模，按 `coordinates` 和 [AST 语法](lean/whole/WHOLE_AST.md)输出 `whole-model-1` JSON。不要向 LLM 提供参考模型或示例答案。评测脚本在本地运行，不调用 LLM。单题保存为 `model.json`，全量评测按导出的题号保存为 `submissions/Pxxxx.json`。题号不连续。根据评测范围任选一条命令。

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

单题读取 `whole`。只有 `equivalent` 表示已证等价，`different` 表示已证不等价，`unknown` 表示未判定。批量结果见 `whole_counts`、`stage_counts` 和 `evaluator_errors`。只评部分题时去掉 `--require-all`，`missing` 会列出缺交题号。

全部 250 题均支持新模型的整模检查，以各题的 `reference_scope` 为准。例如 P0502 仅核验给定状态和续值下的一步 Bellman 递推。[建模指南](lean/README.zh-CN.md)另列了各题假设、条件判定和历史证明回放方法。

### 2. 端到端求解实验

[下载评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Evaluation.zip) · [示例求解器](tools/examples/solve_p0543.py) · [评测入口](tools/evaluate_solution.py) · [求解指南](tools/README.zh-CN.md)

**提交者必须提供可运行的求解源代码。** 我们在指定实例上回放代码，用独立检查器验证回放生成的解。无需另交解文件或目标值。只交答案、截图或运行日志无法参加回放评测。

1. **提交者编写求解器。** 使用 `problem_description/with_symbols/` 下的有符号题面和指定实例的完整数据，自行编写或让 LLM 生成单文件 Python 程序。程序必须从输入计算解，不能硬编码答案或读取参考解。
2. **评测方回放。** 我们将提交的程序和指定实例的原始数据复制到新的临时目录，使用 `--solver` 运行程序，由程序写出解文件。超时、运行出错或未生成解时，回放未完成。
3. **评测方验解与计分。** 题内检查器按该题的核验范围检查回放生成的解，并复算目标值。回放通过须同时满足退出码为 0、`replayed=true`、`passed=true`。当复算目标值与同一实例的公开最优值可比时，评测器计算相对差距 **Gap**。`gap=null` 表示无法计算，不能当作 0。

#### 自动化求解与复核

**第 1 步　准备文件。** 下载并解压上方评测包，在 `ORtopia-Evaluation/` 目录打开终端。评测包只含下方这一个求解实例，换题请使用当前仓库。在根目录确认能看到 `tools/evaluate_solution.py` 和 `optimization_problem_sets/`，使用 Python 3.10 或更高版本，保留文件原始换行符。使用 Git 新克隆时，可给 `git clone` 加上 `-c core.autocrlf=false`，避免自动换行转换导致指纹校验失败。单独下载的 Lean 包和 Starter 包不含这个评测入口。

**第 2 步　按系统选择一段命令，整段运行。** 命令会创建 Python 虚拟环境、安装 NumPy 2.x，并在 **P0543 / small / I001** 上把示例求解器当作提交代码回放。求解器根据种子还原数据，枚举分组符号组合。评测器先检查新生成的解，再单独读取保存的解复核一次。每次运行都会在 `runs/` 下新建目录并打印路径。求解和每次检查各限时 120 秒。示例在本地运行，无需调用 LLM 或安装 Lean。

<details>
<summary><strong>Linux / macOS（Bash，使用 python3）</strong></summary>

```bash
(
  set -eu
  py=.venv-ortopia/bin/python
  if [ ! -x "$py" ]; then python3 -m venv .venv-ortopia; fi
  "$py" -m pip install "numpy>=2,<3"

  mkdir -p runs
  out=$(mktemp -d runs/P0543-small-I001.XXXXXXXX)
  echo "Results in $out"
  cmd=("$py" tools/evaluate_solution.py P0543 small I001
       --solution "$out/answer.json" --timeout 120)

  "${cmd[@]}" --solver tools/examples/solve_p0543.py > "$out/solve.json"
  "${cmd[@]}" > "$out/check.json"

  "$py" - "$out" <<'PY'
import json, sys
from pathlib import Path

for name, replay in [("solve", True), ("check", False)]:
    report = Path(sys.argv[1]) / (name + ".json")
    r = json.loads(report.read_bytes())
    if not (r["replayed"] is replay and r["passed"] is True
            and r["objective"] == r["optimum"] == -2290 and r["gap"] == 0):
        raise SystemExit(f"Unexpected result in {report}")
    print(name, "OK", r["objective"], r["gap"])
PY
)
```

</details>

<details>
<summary><strong>Windows（PowerShell，使用 python）</strong></summary>

```powershell
& {
    $ErrorActionPreference = 'Stop'
    $py = '.\.venv-ortopia\Scripts\python.exe'
    if (-not (Test-Path $py)) { python -m venv .venv-ortopia }
    & $py -m pip install "numpy>=2,<3"
    if ($LASTEXITCODE -ne 0) { throw 'NumPy installation failed' }

    $out = "runs/P0543-small-I001.$([guid]::NewGuid())"
    New-Item -ItemType Directory -Path $out -Force | Out-Null
    Write-Host "Results in $out"
    $cmd = @('tools/evaluate_solution.py', 'P0543', 'small', 'I001',
             '--solution', "$out/answer.json", '--timeout', '120')

    foreach ($stage in 'solve', 'check') {
        $extra = @()
        if ($stage -eq 'solve') { $extra = @('--solver', 'tools/examples/solve_p0543.py') }
        $json = & $py @cmd @extra
        $code = $LASTEXITCODE
        $json | Set-Content -Encoding utf8 -LiteralPath "$out/$stage.json"
        if ($code -ne 0) { throw "Exit $code. Check $out/$stage.json" }
        $r = $json | ConvertFrom-Json
        if ($r.replayed -ne ($stage -eq 'solve') -or $r.passed -ne $true -or
            $r.objective -ne -2290 -or $r.optimum -ne -2290 -or $r.gap -ne 0) {
            throw "Unexpected result in $out/$stage.json"
        }
        Write-Host "$stage OK $($r.objective) $($r.gap)"
    }
}
```

</details>

**第 3 步　核对结果。** 终端应先后显示 `solve OK` 和 `check OK`。本例两份回执都必须满足 `passed=true`、`objective=-2290`、`optimum=-2290`、`gap=0`。任何一项不符，流程都会停止。

| 输出目录中的文件 | 用途 |
| --- | --- |
| `answer.json` | 回放时由程序写出的解，包含本例的决策证书和目标值。 |
| `solve.json` | 运行求解器后立即验解的回执，`replayed=true`。 |
| `check.json` | 省略 `--solver`，只复核同一份已保存的解，`replayed=false`。 |

评测器退出码 0 表示验解通过，1 表示拒绝，2 表示未判定或运行出错。若流程中止，请查看终端信息和最后一份回执中的 `reason` 或 `checker.reason`。

#### 提交自己的求解代码

1. 从[题号索引](tools/generators/problem_index.json)找到题目，按实际目录名选择 `data_instances/<档位>/<实例号>/`。保留同目录的 `data.npz` 等附件。使用 LLM 时，提供题面、完整输入、数据还原规则和该档的解格式，不要向模型提供参考解、证明文件、参考程序或检查器源码。
2. 提交一个 Python 源文件（如 `my_solver.py`），注明适用的题号、档位、实例号和所需依赖。程序从 `sys.argv[1]` 指定的路径读取实例 JSON，按题目约定把解写入 `sys.argv[2]` 指定的 JSON 文件。附件相对于输入文件定位。只在终端打印目标值无法验解。
3. 可先用下面的回放命令自测。正式评测时，我们使用自己的原始实例重新运行提交的程序。

#### 评测方回放命令

先审阅代码，在无凭据、限制网络和文件访问的隔离环境中安装所需依赖，将原始数据、参考文件和检查器设为只读。临时目录和 Python 虚拟环境本身不能隔离不受信任的代码。

从仓库或评测包根目录运行以下命令，替换程序路径、题号、档位和实例号。每次都在 `optimization_problem_sets/` 之外指定尚不存在的解文件。若沿用上方示例环境，将 `python` 换成 `.venv-ortopia/bin/python`（Linux 或 macOS）或 `.\.venv-ortopia\Scripts\python.exe`（Windows）。

```text
python tools/evaluate_solution.py P0543 small I001 --solver my_solver.py --solution my_answer.json --timeout 120
```

核对命令输出的 JSON 回执。`replayed=true` 只表示程序正常退出且输出文件已保存。是否验解通过看 `passed`，计分采用检查器核验的目标值。省略 `--solver` 只会复核已有文件，回执为 `replayed=false`，不能替代正式回放。上方示例的预期分数只适用于 P0543 的 small/I001。

## 分级下载

首次体验建议下载 **[Starter（4.94 MB）](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Starter.zip)**。四档均覆盖 250 道题，任选一档即可，无需克隆整个仓库。

| 下载入口 | 下载大小 | 包含内容 |
| --- | ---: | --- |
| [Starter](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Starter.zip) | 4.94 MB | 中英文题面（纯文字和带符号两种版本）、250 个小实例、提交模板和题号索引 |
| [Lite](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Lite.zip) | 30.49 MB | Starter 加参考模型、求解与校验代码、生成器、Lean 文件及小实例的解或目标值上下界 |
| [Standard](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Standard.zip) | 46.48 MB | Lite 加中实例及对应结果，共 500 个实例 |
| [Benchmark](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Benchmark.zip) | 1.69 GB | Standard 加大实例及对应结果，共 750 个实例 |
| [真实数据按题下载](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/fetch_data.py) | 按题计 | 另有 250 个真实运营实例及对应结果。也可按题补充大实例 |

解压后用[题号索引](https://github.com/ORTOPIA/ORtopia-bench/blob/e04cd2505bb0990ad6f1441edf0427f37db19db9/tools/generators/problem_index.json)定位题目目录。四档均保留原文件路径，省略展示图片和真实数据。运行代码时需另行安装相应依赖。

**按题下载**

将 [fetch_data.py](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/fetch_data.py) 保存到解压后的根目录，使用 Python 3.8 或更高版本运行。以下命令先预估 P0001 的真实数据大小，再下载到原目录。中断后可重复运行。

```bash
python fetch_data.py P0001 --dry-run
python fetch_data.py P0001
```

[更多用法与版本说明](https://github.com/ORTOPIA/ORtopia-bench/releases/tag/downloads-e04cd250) · [SHA-256 校验文件](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/SHA256SUMS.txt)

## 按领域浏览

领域划分与官网一致，题数仅统计本仓库收录的问题。点击领域查看全部题目，或从示例打开单题的中文说明。

| 应用领域 | 题数 | 示例 |
| --- | ---: | --- |
| [货运与配送调度](optimization_problem_sets/01a_freight_delivery/) | 35 | [P0004 · 众包配送的订单分配与高峰期报酬](optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM%28UTD-24%29_2022/README.zh-CN.md) |
| [仓储与供应链规划](optimization_problem_sets/01b_warehousing_supply_chain_planning/) | 26 | [P0024 · 兼顾营养与口味的食品篮采购配送](optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR%28UTD-24%29_2025/README.zh-CN.md) |
| [工业生产、作业调度](optimization_problem_sets/02_industrial_production_scheduling/) | 5 | [P0006 · 多工厂生产与销售计划](optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC%28UTD-24%29_2025/README.zh-CN.md) |
| [公交与共享出行运营](optimization_problem_sets/03a_public_transit_shared_mobility/) | 31 | [P0027 · 多种出行方式下的公交线网设计](optimization_problem_sets/03a_public_transit_shared_mobility/Adoption-Aware-Multimodal-Transit-Design_IJOC%28UTD-24%29_2024/README.zh-CN.md) |
| [道路规划与车辆控制](optimization_problem_sets/03b_road_planning_vehicle_control/) | 9 | [P0190 · 交叉口信号配时与车道分配](optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/README.zh-CN.md) |
| [城市轨道交通](optimization_problem_sets/04_urban_rail_transit/) | 8 | [P0151 · 考虑车辆周转与乘客排队的列车调度](optimization_problem_sets/04_urban_rail_transit/Train-Platoon-And-Fleet-Scheduling_TRB_2024/README.zh-CN.md) |
| [民航、铁路与海运港口](optimization_problem_sets/05_aviation_rail_maritime_ports/) | 16 | [P0525 · 班轮沿途各港口的加油决策](optimization_problem_sets/05_aviation_rail_maritime_ports/Stochastic-Ship-Refueling_TRE_2017/README.zh-CN.md) |
| [无人机](optimization_problem_sets/06_unmanned_aerial_vehicles/) | 11 | [P0010 · 无人机与配送员接力送货](optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/README.zh-CN.md) |
| [能源与基础设施](optimization_problem_sets/07_energy_infrastructure/) | 24 | [P0013 · 电力市场中的发电、储能与售电计划](optimization_problem_sets/07_energy_infrastructure/Electricity-Market-Generation-And-Storage_IJOC%28UTD-24%29_2022/README.zh-CN.md) |
| [金融与商业](optimization_problem_sets/08_finance_business/) | 37 | [P0115 · 网约车定价与司机报酬](optimization_problem_sets/08_finance_business/Ridesharing-Pricing-And-Driver-Compensation_TRC_2022/README.zh-CN.md) |
| [医疗](optimization_problem_sets/09_healthcare/) | 12 | [P0001 · 多站点诊疗的患者预约安排](optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM%28UTD-24%29_2024/README.zh-CN.md) |
| [应急响应](optimization_problem_sets/10_emergency_response/) | 6 | [P0018 · 急救无人机基地选址](optimization_problem_sets/10_emergency_response/Opioid-Emergency-Drone-Base-Planning_OR%28UTD-24%29_2025/README.zh-CN.md) |
| [信息与量子技术](optimization_problem_sets/11_information_quantum_technology/) | 4 | [P0049 · 考虑噪声与串扰的量子位布局](optimization_problem_sets/11_information_quantum_technology/Noise-Aware-Quantum-Circuit-Mapping_IJOC%28UTD-24%29_2025/README.zh-CN.md) |
| [通用优化与网络建模](optimization_problem_sets/12_general_optimization_network_modeling/) | 26 | [P0537 · 全局优化中的并行实验选择](optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Bayesian-Global-Optimization_OR%28UTD-24%29_2020/README.zh-CN.md) |
| **合计** | **250** | |
