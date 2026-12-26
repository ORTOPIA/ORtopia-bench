# ORtopia-bench

<details name="ortopia-language">
<summary><strong>简体中文</strong></summary>

<a name="ortopia-bench-中文版"></a>[ORtopia 数据集官网](https://ortopia.ai/dataset/?lang=zh)

ORtopia-bench 是面向大语言模型的运筹优化评测数据集，收录了来自 14 本学术期刊的 **250 道题**，覆盖 **14 个应用领域**。每题配有小、中、大三种规模的实例各 1 个，以及 1 个基于真实运营数据构建的实例，共 **1,000 个实例**。

每道题都提供中英文题面、参考数学模型、求解代码和可行性检查器。求解结果包括最优解、参考解或目标值上下界，具体取决于实例。

ORtopia-bench 还收录了两类传统数学规划求解器通常无法直接完整求解的问题。第一类问题的数学结构十分复杂，通常无法在保留原问题数学本质的前提下，将其完整地转化为 Gurobi 能够直接处理的模型。对于第二类问题，即使在理论上，也不存在一种通用算法能保证在有限时间内精确求解该类问题的所有实例。

## 如何评测

### 1. 用 Lean 检查数学模型

[下载 Lean 评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-250-v4.3/ORtopia-Lean.zip) · [环境配置与批量检查](lean/README.zh-CN.md) · [AST 格式](lean/whole/WHOLE_AST.md)

Lean 按 [`PlanGraph.Equivalent`](lean/whole/PlanGraph.lean) 判断重构是否有效。两个模型的优化方向必须一致。在参考模型的数学条件下，从任一模型选取一个可行解，都能在另一模型中找到公开方案和目标值完全相同的可行解。无需逐条对齐公式或证明输入域一致。每份模型的验证时限为 3600 秒。

配置好 [Lean 环境](lean/README.zh-CN.md)后，在仓库或评测包根目录运行 [lean/evaluate.py](lean/evaluate.py)。全部 250 题都可使用以下流程，请将 `P0543` 统一替换为所选[题号](tools/generators/problem_index.json)。

**独立建模。** 只把 `input.json` 的 `statement` 交给 LLM。让它自定义符号，用中文说明集合、索引、参数、决策变量、每条约束和目标函数的业务含义。

```bash
python3 lean/evaluate.py P0543 --input --lang zh --out input.json
```

**生成带中文含义的 AST。** 建模完成后再导出字段表。按 [AST 格式](lean/whole/WHOLE_AST.md)将模型保存为 `model.json`。评测器根据 `bindings` 中的中文 `meaning` 匹配字段，自动将 AST 转为 Lean 代码。

```bash
python3 lean/evaluate.py P0543 --schema --out schema.json
```

**运行 Lean 检查。**

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
```

查看 `verdict.json` 的 `whole` 字段。`equivalent` 表示已证等价，`different` 表示已证不等价，`unknown` 表示证明搜索未得出结论。超时会返回 `not-graded`，`stage` 为 `referee-timeout`。

### 2. 端到端求解实验

你负责前 3 步，提交求解代码后，由我们完成第 4 步。

**第 1 步　准备发给大模型的三份材料**

在仓库根目录运行以下命令。使用分级下载包时，先将 [prepare.py](https://raw.githubusercontent.com/ORTOPIA/ORtopia-bench/main/prepare.py) 保存到解压后含 `tools/` 和 `optimization_problem_sets/` 的目录。

```bash
python prepare.py P0543 small I001
```

**目的**　一次取出带符号的题面、所选实例的全部数据和解的 JSON 格式模板。

**输入**　[题号](tools/generators/problem_index.json) `P0543`、规模 `small`、实例号 `I001`。默认使用英文题面，中文版加 `--lang zh`。

**输出**　本例在 `inputs/` 下生成以下三个文件。将命令列出的全部文件一起发给大模型。

- `problem.md` 是带符号的题面。
- `instance.json` 是实例数据。若该实例还有其他文件，脚本会一并复制并保留子目录。
- `solution_template.json` 规定解的字段和编码方式。

**第 2 步　自行设计提示词和求解流程**

由你决定如何使用 LLM 编写求解代码。你可以让 LLM 一次生成完整程序，也可以分多轮完成问题分析、算法设计、代码生成和调试。

**第 3 步　提交求解代码**

将最终的求解程序保存为单个 Python 文件 `my_solver.py`，按[回放接口](tools/README.zh-CN.md#3-提交求解代码)读写数据。提交该文件并注明题号、档位、实例号和所需依赖。无需提交提示词、对话记录、解文件或运行日志。

**第 4 步　我们回放并评测**

我们在指定实例上运行你提交的程序，调用题内检查器验证解的可行性、复算目标值，再计算相对差距（Gap）。登记为参考值的实例还会给出 `reference_passed`，只有可行解目标值等于或优于参考值才算参考解达标。[查看完整示例和评测命令](tools/README.zh-CN.md)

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

</details>

<details name="ortopia-language" open>
<summary><strong>English</strong></summary>

<a name="english"></a>[ORtopia dataset](https://ortopia.ai/en/dataset/)

ORtopia-bench is an operations research benchmark for large language models. It contains **250 problems** from 14 academic journals across **14 application domains**. Each problem has a small, a medium and a large instance, plus one built from real operational data, for **1,000 instances** in total.

Each problem includes English and Chinese statements, a reference formulation, solver code and a feasibility checker. Results include optimal solutions, reference solutions or objective bounds, depending on the instance.

ORtopia-bench also includes two classes of problems that conventional mathematical programming solvers typically cannot solve directly in full. Problems in the first class generally cannot be reformulated for Gurobi without altering their underlying mathematical structure. For the second class, even in theory, no general algorithm can guarantee an exact answer in finite time for every instance.

## How to evaluate a model

### 1. Check a mathematical model with Lean

[Download the Lean evaluator](https://github.com/ORTOPIA/ORtopia-bench/releases/download/lean-250-v4.3/ORtopia-Lean.zip) · [Setup and batch grading](lean/README.md) · [AST format](lean/whole/WHOLE_AST.md)

Lean uses [`PlanGraph.Equivalent`](lean/whole/PlanGraph.lean) to check reformulations. The optimization directions must agree. Under the reference assumptions, each feasible solution of either model must have a counterpart in the other with the same public plan and exactly the same objective value. Formulas need no one-to-one correspondence, and input domains need not match. Each submission has a 3600-second verification limit.

After [setting up Lean](lean/README.md), run [lean/evaluate.py](lean/evaluate.py) from the repository or extracted package root. For any of the 250 problems, replace `P0543` throughout with your [problem ID](tools/generators/problem_index.json).

**Formulate the model independently.** Give the LLM only the `statement` in `input.json`. Ask it to choose its own symbols and describe each set, index, parameter, decision variable, constraint and objective in Chinese.

```bash
python3 lean/evaluate.py P0543 --input --lang en --out input.json
```

**Encode the model.** Once the formulation is complete, export the field dictionary. Save the [annotated JSON AST](lean/whole/WHOLE_AST.md) as `model.json`. The evaluator matches fields by their Chinese `meaning` in `bindings` and translates the AST into Lean automatically.

```bash
python3 lean/evaluate.py P0543 --schema --out schema.json
```

**Check the model with Lean.**

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
```

Read `whole` in `verdict.json`. `equivalent` means Lean proved equivalence, `different` means Lean disproved it, and `unknown` means the proof search was inconclusive. A timeout returns `not-graded` with `stage` set to `referee-timeout`.

### 2. End-to-end problem solving

You complete steps 1–3. Once you submit the solver, we handle step 4.

**Step 1. Prepare the three inputs for the LLM**

Run this command from the repository root. If you use a download package, first save [prepare.py](https://raw.githubusercontent.com/ORTOPIA/ORtopia-bench/main/prepare.py) in the extracted directory containing `tools/` and `optimization_problem_sets/`.

```bash
python prepare.py P0543 small I001
```

**Purpose**　Collect the symbolic problem statement, all data for the selected instance and the JSON solution template.

**Inputs**　[Problem ID](tools/generators/problem_index.json) `P0543`, tier `small` and instance ID `I001`. The statement is in English by default. Add `--lang zh` for Chinese.

**Output**　This example creates three files in `inputs/`. Give the LLM every file listed by the command.

- `problem.md` contains the symbolic statement.
- `instance.json` contains the instance data. The script also copies any other files in the selected instance directory, preserving subdirectories.
- `solution_template.json` specifies the fields and encoding of the solution.

**Step 2. Design your own prompts and workflow**

You decide how to use the LLM to develop the solver. You can generate the entire program in one pass or use several rounds to analyze the problem, design an algorithm, write code and debug it.

**Step 3. Submit the solver code**

Save the final solver as one Python file, `my_solver.py`, using the [replay interface](tools/README.md#3-submit-the-solver-code) for input and output. Submit this file with the problem ID, tier, case ID and required dependencies. You do not need to submit prompts, chat transcripts, solution files or run logs.

**Step 4. We replay and evaluate your code**

We run your solver on the original instance data. The problem’s checker verifies feasibility and recomputes the objective. We then calculate the relative gap (Gap). For instances registered with a reference value, `reference_passed` is true only when the feasible objective equals or improves on that reference in the problem’s objective direction. [See a worked example and the evaluation command](tools/README.md)

## Downloads

Start with **[Starter (4.94 MB)](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Starter.zip)** to explore the dataset. Each ZIP covers all 250 problems. Choose one package to get started without cloning the repository.

| Download | Size | Contents |
| --- | ---: | --- |
| [Starter](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Starter.zip) | 4.94 MB | English and Chinese statements with and without notation, 250 small inputs, solution templates and the problem index |
| [Lite](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Lite.zip) | 30.49 MB | Starter plus reference formulations, solver and checker code, generators, Lean files and small-instance results or bounds |
| [Standard](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Standard.zip) | 46.48 MB | Lite plus medium instances and results, for 500 instances in total |
| [Benchmark](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/ORtopia-Benchmark.zip) | 1.69 GB | Standard plus large instances and results, for 750 instances in total |
| [Real-world data by problem](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/fetch_data.py) | Varies | Fetch any of the 250 real-world instances and results. Large instances are also available individually. |

Use the [problem index](https://github.com/ORTOPIA/ORtopia-bench/blob/e04cd2505bb0990ad6f1441edf0427f37db19db9/tools/generators/problem_index.json) to locate each problem after extraction. All ZIPs preserve repository paths and omit display images and real-world data. Install solver and checker dependencies separately.

**Download by problem**

Save [fetch_data.py](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/fetch_data.py) in the extracted root and run it with Python 3.8 or later. These commands estimate the size of the real-world data for P0001 and then fetch it. Repeat the download command to resume.

```bash
python fetch_data.py P0001 --dry-run
python fetch_data.py P0001
```

[Usage and release notes](https://github.com/ORTOPIA/ORtopia-bench/releases/tag/downloads-e04cd250) · [SHA-256 checksums](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-e04cd250/SHA256SUMS.txt)

## Browse by domain

The domains follow the ORtopia website. Counts cover only the problems in this repository. Select a domain to browse its problems or open an example directly.

| Application domain | Problems | Example |
| --- | ---: | --- |
| [Freight and Delivery](optimization_problem_sets/01a_freight_delivery/) | 35 | [P0004 · Assigning delivery orders and setting peak-hour pay](optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM%28UTD-24%29_2022/) |
| [Warehousing and Supply Chain Planning](optimization_problem_sets/01b_warehousing_supply_chain_planning/) | 26 | [P0024 · Procuring and delivering nutritious food baskets](optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR%28UTD-24%29_2025/) |
| [Manufacturing and Scheduling](optimization_problem_sets/02_industrial_production_scheduling/) | 5 | [P0006 · Planning production and sales across factories](optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC%28UTD-24%29_2025/) |
| [Public Transit and Shared Mobility](optimization_problem_sets/03a_public_transit_shared_mobility/) | 31 | [P0027 · Designing a multimodal transit network](optimization_problem_sets/03a_public_transit_shared_mobility/Adoption-Aware-Multimodal-Transit-Design_IJOC%28UTD-24%29_2024/) |
| [Road Planning and Vehicle Control](optimization_problem_sets/03b_road_planning_vehicle_control/) | 9 | [P0190 · Timing traffic signals and assigning lanes](optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/) |
| [Urban Rail Transit](optimization_problem_sets/04_urban_rail_transit/) | 8 | [P0151 · Scheduling trains with fleet and passenger constraints](optimization_problem_sets/04_urban_rail_transit/Train-Platoon-And-Fleet-Scheduling_TRB_2024/) |
| [Aviation, Rail and Ports](optimization_problem_sets/05_aviation_rail_maritime_ports/) | 16 | [P0525 · Choosing where and how much to refuel a ship](optimization_problem_sets/05_aviation_rail_maritime_ports/Stochastic-Ship-Refueling_TRE_2017/) |
| [Drones](optimization_problem_sets/06_unmanned_aerial_vehicles/) | 11 | [P0010 · Coordinating couriers and drones for relay deliveries](optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/) |
| [Energy and Infrastructure](optimization_problem_sets/07_energy_infrastructure/) | 24 | [P0013 · Scheduling power generation, storage and sales](optimization_problem_sets/07_energy_infrastructure/Electricity-Market-Generation-And-Storage_IJOC%28UTD-24%29_2022/) |
| [Finance and Business](optimization_problem_sets/08_finance_business/) | 37 | [P0115 · Setting ride-hailing fares and driver pay](optimization_problem_sets/08_finance_business/Ridesharing-Pricing-And-Driver-Compensation_TRC_2022/) |
| [Healthcare](optimization_problem_sets/09_healthcare/) | 12 | [P0001 · Scheduling patients across clinical stations](optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM%28UTD-24%29_2024/) |
| [Emergency Response](optimization_problem_sets/10_emergency_response/) | 6 | [P0018 · Locating emergency drone bases](optimization_problem_sets/10_emergency_response/Opioid-Emergency-Drone-Base-Planning_OR%28UTD-24%29_2025/) |
| [Information and Quantum Technologies](optimization_problem_sets/11_information_quantum_technology/) | 4 | [P0049 · Placing qubits under noise and crosstalk](optimization_problem_sets/11_information_quantum_technology/Noise-Aware-Quantum-Circuit-Mapping_IJOC%28UTD-24%29_2025/) |
| [Optimization and Network Models](optimization_problem_sets/12_general_optimization_network_modeling/) | 26 | [P0537 · Selecting parallel experiments for global optimization](optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Bayesian-Global-Optimization_OR%28UTD-24%29_2020/) |
| **Total** | **250** | |

</details>
