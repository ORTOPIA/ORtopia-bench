<a name="english"></a>

# Arrival Probing, Acceptance, and Rejection Problem

[English](#english) · [简体中文](#chinese)

**P0458** · General Optimization and Network Modeling

**Source paper:** Online Allocation and Pricing: Constant Regret via Bellman Inequalities

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Each arrival may be accepted, rejected, or probed before a second accept/reject decision. Acceptance and probing consume separate budgets, and rewards are hidden until revealed.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 6 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 6 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 6 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 6 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 6 pages](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6 of 6 pages](assets/mathematical_model/page-06.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Requests arrive one at a time. The controller sees the public type first, then either accepts, rejects or spends a probe to learn the reward before deciding. Acceptance and probing draw on separate budgets. Each period, a linear program uses remaining resources and expected arrivals to score the available actions, balancing an immediate reward against the resources left for later requests.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Vera, Alberto; Banerjee, Siddhartha; Gurvich, Itai. (2021). Online Allocation and Pricing: Constant Regret via Bellman Inequalities. Operations Research, 69(3), 821–840. [DOI: 10.1287/opre.2020.2061](https://doi.org/10.1287/opre.2020.2061)

```bibtex
@article{P0458,
  author = {Vera, Alberto and Banerjee, Siddhartha and Gurvich, Itai},
  title = {{Online Allocation and Pricing: Constant Regret via Bellman Inequalities}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {3},
  pages = {821--840},
  doi = {10.1287/opre.2020.2061},
  url = {https://doi.org/10.1287/opre.2020.2061}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2020.2061) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2020.2061) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2020.2061) · [Paper PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

Small instances I001, I002 and I003 contain 262 × 132, 262 × 132, 262 × 132 variables × constraints, respectively (each primary allocation LP with 64 reward outcomes).

The instances execute Algorithm 2 in its prescribed information order and report the realized total reward alongside a conditional offline benchmark. That benchmark observes the full public-type sequence and averages over hidden subtypes. The optimality certificates cover the linear subproblems used in execution.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

The large instances contain about 333,000 public types, each with two positive-probability reward outcomes. Two periods share one hiring slot. Before revealing the observed type, Algorithm 2 solves a full Eq. (7) LP. Each individual LP has at least one million variables and one million rows. The checker validates its primal and dual certificates, then replays the realized policy, conditional offline DP and optimal-face diagnostics.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

- `variables` — `{"algorithm2_periods": [{"first_action": null, "second_action": null}]}`

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 到达对象探测、接受与拒绝决策问题

[English](#english) · [简体中文](#chinese)

**P0458** · 通用优化与网络建模

**论文原名：** Online Allocation and Pricing: Constant Regret via Bellman Inequalities

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

每个对象到达时可直接接受、拒绝，或消耗探测额度揭示收益后再决定；接受额度与探测额度分别管理。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

请求依次到达，管理者先看到公开类型，实际收益仍未知。它可以立即接受或拒绝，也可以耗用一次探查机会，在了解收益后再决定。接受和探查分别占用两种预算。管理者每期根据剩余资源和预期到达量求解线性规划，用所得评分指导眼前的选择，在为以后的请求保留资源的同时争取收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Vera, Alberto; Banerjee, Siddhartha; Gurvich, Itai. (2021). Online Allocation and Pricing: Constant Regret via Bellman Inequalities. Operations Research, 69(3), 821–840. [DOI: 10.1287/opre.2020.2061](https://doi.org/10.1287/opre.2020.2061)

```bibtex
@article{P0458,
  author = {Vera, Alberto and Banerjee, Siddhartha and Gurvich, Itai},
  title = {{Online Allocation and Pricing: Constant Regret via Bellman Inequalities}},
  journal = {Operations Research},
  year = {2021},
  volume = {69},
  number = {3},
  pages = {821--840},
  doi = {10.1287/opre.2020.2061},
  url = {https://doi.org/10.1287/opre.2020.2061}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2020.2061) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2020.2061) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2020.2061) · [论文 PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 完整所选模型及来源限制说明 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 所选模型与输入范围

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 262 × 132, 262 × 132, 262 × 132（每次主要分配线性规划，含 64 种支付结果）。

样例按算法 2 的信息顺序执行，分别报告实际累计收益和离线参照值。离线参照已知完整的公开类型序列，对隐藏子类型取条件期望。最优性证书仅针对执行所需的线性子问题。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install gurobipy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I001。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

大实例包含约 33.3 万个公开类型，每类有两个有正概率的奖励结果。两个时段共享一个录用名额。原算法在每次观察当前类型前求解一个完整的公式 (7) 线性规划，各 LP 单独达到双百万。公开解提供原始与对偶证书，检查器还重放决策、条件离线动态规划和最优面诊断。目标值是这条轨迹上的实际收益。

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `instance_id`、`objective_value`、`variables`。

- `variables` — `{"algorithm2_periods": [{"first_action": null, "second_action": null}]}`

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
