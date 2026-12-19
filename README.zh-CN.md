# ORtopia-bench

[English](README.md) · **简体中文** · [ORtopia 数据集官网](https://ortopia.ai/dataset/?lang=zh)

ORtopia-bench 是面向大语言模型的运筹优化评测数据集，收录了来自 14 本学术期刊的 **250 道题**，覆盖 **14 个应用领域**。每题配有小、中、大三种规模的实例各 1 个，以及 1 个基于真实运营数据构建的实例，共 **1,000 个实例**。

每道题都提供中英文题面、参考数学模型、求解代码和可行性检查器。求解结果包括最优解、参考解或目标值上下界，具体取决于实例。

ORtopia-bench 还收录了两类传统数学规划求解器通常无法直接完整求解的问题。第一类问题的数学结构十分复杂，通常无法在保留原问题数学本质的前提下，将其完整地转化为 Gurobi 能够直接处理的模型。对于第二类问题，即使在理论上，也不存在一种通用算法能保证在有限时间内精确求解该类问题的所有实例。

## 如何评测

[下载评测包](https://github.com/ORTOPIA/ORtopia-bench/releases/download/evaluation-250-v1/ORtopia-Evaluation.zip) · [建模环境配置](lean/README.zh-CN.md) · [求解代码与检查器](tools/README.zh-CN.md) · [题号索引](tools/generators/problem_index.json)

评测包包含 **250 题的建模评测**和 **P0543 的小实例求解演示**。也可使用当前仓库。解压后在含有 `lean/` 和 `tools/` 的根目录运行命令，使用 Python 3.10 或更高版本。两项实验分别准备输入，评测脚本在本地运行，不调用 LLM。

| 实验 | 给 LLM 的输入 | LLM 需要返回 | 评测代码 |
| --- | --- | --- | --- |
| 数学建模有效重构 | 无符号题面，输出 AST 时提供公开字段与类型 | 描述整个数学模型的 JSON 抽象语法树（AST） | [lean/evaluate.py](lean/evaluate.py) |
| 端到端求解 | 有符号题面和同一个实例的完整数据 | 求解代码、解和目标值 | [tools/evaluate_solution.py](tools/evaluate_solution.py) |

### 1. 数学建模有效重构实验

按[安装指南](lean/README.zh-CN.md)配置 Lean 4.8.0 和 mathlib v4.8.0。先用[随附的 P0543 模型](lean/whole/examples/P0543.json)自测。第一条只检查格式，第二条实际运行 Lean，应返回 `"stage": "lean"` 和 `"whole": "equivalent"`。

```bash
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json --validate-only
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json
```

**评测自己的模型**时，先导出一道题，也可以一次导出 250 道题到新目录 `inputs/`。

```bash
python3 lean/evaluate.py P0543 --input --lang zh --out input.json
python3 lean/evaluate.py --export-all inputs --lang zh
```

让 LLM 根据 `statement` 建模，按 `coordinates` 和 [AST 语法](lean/whole/WHOLE_AST.md)输出 `whole-model-1` JSON。不要提供参考模型或示例答案。单题保存为 `model.json`，全量评测按导出的题号保存为 `submissions/Pxxxx.json`。题号不连续。根据评测范围任选一条命令。

```bash
python3 lean/evaluate.py P0543 model.json --out verdict.json
python3 lean/evaluate.py --batch submissions --require-all --jobs 4 --out results.json
```

Lean 核对优化方向、合法输入域，以及任意合法输入下可实现的业务决策和对应目标值。以[逐题评测范围](lean/whole/readiness.json)为准，例如 P0502 仅检查一步 Bellman 递推。只有 `equivalent` 表示已证等价，`different` 表示已证不等价，`unknown` 表示未判定。批量结果见 `whole_counts`、`stage_counts` 和 `evaluator_errors`。只评部分题时去掉 `--require-all`，`missing` 会列出缺交题号。

### 2. 端到端求解实验

在独立环境中安装示例依赖，用[示例求解代码](tools/examples/solve_p0543.py)在 P0543 的小实例 I001 上回放并验解。请为 `--solution` 指定新文件名。

```bash
python3 -m pip install "numpy>=2,<3"
python3 tools/evaluate_solution.py P0543 small I001 --solver tools/examples/solve_p0543.py --solution answer.json
```

[题内检查器](optimization_problem_sets/12_general_optimization_network_modeling/Integer-Semidefinite-Optimization-With-Rank-At-Most-One_OR%EF%BC%88UTD-24%EF%BC%89_2022/solver_code/check_feasibility.py)应返回 `passed=true`，复算目标值 `objective=-2290`，公开最优值 `optimum=-2290`，相对差距 `gap=0`。

正式实验使用 `problem_description/with_symbols/` 下的题面和 `data_instances/<档位>/<实例号>/` 中的完整数据。用已审阅的单文件 Python 程序替换 `--solver` 后的路径，或省略 `--solver` 直接检查已有解。回放会执行代码，请在隔离环境中运行。支持范围和输出格式由各题检查器决定，详见[求解指南](tools/README.zh-CN.md)。

## 分级下载

首次体验建议下载 **[Starter（4.95 MB）](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Starter.zip)**。四档均覆盖 250 道题，任选一档即可，无需克隆整个仓库。

| 下载入口 | 下载大小 | 包含内容 |
| --- | ---: | --- |
| [Starter](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Starter.zip) | 4.95 MB | 中英文题面（纯文字和带符号两种版本）、250 个小实例、提交模板和题号索引 |
| [Lite](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Lite.zip) | 24.71 MB | Starter 加参考模型、求解与校验代码、生成器、Lean 文件及小实例的解或目标值上下界 |
| [Standard](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Standard.zip) | 40.70 MB | Lite 加中实例及对应结果，共 500 个实例 |
| [Benchmark](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/ORtopia-Benchmark.zip) | 1.68 GB | Standard 加大实例及对应结果，共 750 个实例 |
| [真实数据按题下载](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/fetch_data.py) | 按题计 | 另有 250 个真实运营实例及对应结果。也可按题补充大实例 |

解压后用[题号索引](https://github.com/ORTOPIA/ORtopia-bench/blob/cc939677cf119bb5f8025c056ed02bc495f30116/tools/generators/problem_index.json)定位题目目录。四档均保留原文件路径，省略展示图片和真实数据。运行代码时需另行安装相应依赖。

**按题下载**

将 [fetch_data.py](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/fetch_data.py) 保存到解压后的根目录，使用 Python 3.8 或更高版本运行。以下命令先预估 P0001 的真实数据大小，再下载到原目录。中断后可重复运行。

```bash
python fetch_data.py P0001 --dry-run
python fetch_data.py P0001
```

[更多用法与版本说明](https://github.com/ORTOPIA/ORtopia-bench/releases/tag/downloads-cc939677) · [SHA-256 校验文件](https://github.com/ORTOPIA/ORtopia-bench/releases/download/downloads-cc939677/SHA256SUMS.txt)

## 按领域浏览

领域划分与官网一致，题数仅统计本仓库收录的问题。点击领域查看全部题目，或从示例打开单题的中文说明。

| 应用领域 | 题数 | 示例 |
| --- | ---: | --- |
| [货运与配送调度](optimization_problem_sets/01a_freight_delivery/) | 35 | [P0004 · 众包配送的订单分配与高峰期报酬](optimization_problem_sets/01a_freight_delivery/Crowdsourced-Last-Mile-Delivery_MSOM%EF%BC%88UTD-24%EF%BC%89_2022/README.zh-CN.md) |
| [仓储与供应链规划](optimization_problem_sets/01b_warehousing_supply_chain_planning/) | 26 | [P0024 · 兼顾营养与口味的食品篮采购配送](optimization_problem_sets/01b_warehousing_supply_chain_planning/Food-Aid-Basket-And-Distribution_OR%EF%BC%88UTD-24%EF%BC%89_2025/README.zh-CN.md) |
| [工业生产、作业调度](optimization_problem_sets/02_industrial_production_scheduling/) | 5 | [P0006 · 多工厂生产与销售计划](optimization_problem_sets/02_industrial_production_scheduling/Uncertain-Supply-Demand-Production-Planning_IJOC%EF%BC%88UTD-24%EF%BC%89_2025/README.zh-CN.md) |
| [公交与共享出行运营](optimization_problem_sets/03a_public_transit_shared_mobility/) | 31 | [P0027 · 多种出行方式下的公交线网设计](optimization_problem_sets/03a_public_transit_shared_mobility/Adoption-Aware-Multimodal-Transit-Design_IJOC%EF%BC%88UTD-24%EF%BC%89_2024/README.zh-CN.md) |
| [道路规划与车辆控制](optimization_problem_sets/03b_road_planning_vehicle_control/) | 9 | [P0190 · 交叉口信号配时与车道分配](optimization_problem_sets/03b_road_planning_vehicle_control/Mixed-Traffic-Intersection-And-Lane-Coordination_TRC_2024/README.zh-CN.md) |
| [城市轨道交通](optimization_problem_sets/04_urban_rail_transit/) | 8 | [P0151 · 考虑车辆周转与乘客排队的列车调度](optimization_problem_sets/04_urban_rail_transit/Train-Platoon-And-Fleet-Scheduling_TRB_2024/README.zh-CN.md) |
| [民航、铁路与海运港口](optimization_problem_sets/05_aviation_rail_maritime_ports/) | 16 | [P0525 · 班轮沿途各港口的加油决策](optimization_problem_sets/05_aviation_rail_maritime_ports/Stochastic-Ship-Refueling_TRE_2017/README.zh-CN.md) |
| [无人机](optimization_problem_sets/06_unmanned_aerial_vehicles/) | 11 | [P0010 · 无人机与配送员接力送货](optimization_problem_sets/06_unmanned_aerial_vehicles/Courier-Drone-Relay-Delivery_TRB_2025/README.zh-CN.md) |
| [能源与基础设施](optimization_problem_sets/07_energy_infrastructure/) | 24 | [P0013 · 电力市场中的发电、储能与售电计划](optimization_problem_sets/07_energy_infrastructure/Electricity-Market-Generation-And-Storage_IJOC%EF%BC%88UTD-24%EF%BC%89_2022/README.zh-CN.md) |
| [金融与商业](optimization_problem_sets/08_finance_business/) | 37 | [P0115 · 网约车定价与司机报酬](optimization_problem_sets/08_finance_business/Ridesharing-Pricing-And-Driver-Compensation_TRC_2022/README.zh-CN.md) |
| [医疗](optimization_problem_sets/09_healthcare/) | 12 | [P0001 · 多站点诊疗的患者预约安排](optimization_problem_sets/09_healthcare/Tandem-Clinic-Patient-Appointments_MSOM%EF%BC%88UTD-24%EF%BC%89_2024/README.zh-CN.md) |
| [应急响应](optimization_problem_sets/10_emergency_response/) | 6 | [P0018 · 急救无人机基地选址](optimization_problem_sets/10_emergency_response/Opioid-Emergency-Drone-Base-Planning_OR%EF%BC%88UTD-24%EF%BC%89_2025/README.zh-CN.md) |
| [信息与量子技术](optimization_problem_sets/11_information_quantum_technology/) | 4 | [P0049 · 考虑噪声与串扰的量子位布局](optimization_problem_sets/11_information_quantum_technology/Noise-Aware-Quantum-Circuit-Mapping_IJOC%EF%BC%88UTD-24%EF%BC%89_2025/README.zh-CN.md) |
| [通用优化与网络建模](optimization_problem_sets/12_general_optimization_network_modeling/) | 26 | [P0537 · 全局优化中的并行实验选择](optimization_problem_sets/12_general_optimization_network_modeling/Parallel-Bayesian-Global-Optimization_OR%EF%BC%88UTD-24%EF%BC%89_2020/README.zh-CN.md) |
| **合计** | **250** | |
