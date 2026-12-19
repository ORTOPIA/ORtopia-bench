<a name="english"></a>

# Single-Vehicle Service Request Acceptance, Routing, and Waiting Problem

[English](#english) · [简体中文](#chinese)

**P0459** · Warehousing, Logistics and Supply Chains

**Source paper:** Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A single vehicle accepts new requests, chooses its next stop, or waits, while preserving committed service and a feasible return to the depot within the workday.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 3 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 3 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 3 pages](assets/mathematical_model/page-03.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A service vehicle leaves its depot with a set of booked customers. During the day, new requests appear at uncertain times and locations. The driver can accept or reject each request and choose the next stop or wait in place. Every acceptance creates a commitment, so each decision must leave time to finish all assigned visits and return to the depot. The objective is to maximize the expected number of new requests accepted and served.
<!-- benchmark:scenario-summary:end -->


One vehicle must visit a previously committed customer. On arrival it observes a specific request address in each of two regions. It chooses which requests to accept and must return to the depot by the deadline. The three large cases have 1,000,000, 1,002,001 and 1,004,004 distinct positive-probability address pairs. Each contributes a reachable state value and at least one action inequality in the original Bellman LP. Gurobi solves the equivalent two-objective Bellman LP after relabeling addresses with identical road travel data. The checker recomputes the attainable service count for every pair and verifies the original feasible actions.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Ulmer, Marlin W.; Goodson, Justin C.; Mattfeld, Dirk C.; Hennig, Marco. (2019). Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests. Transportation Science, 53(1), 185–202. [DOI: 10.1287/trsc.2017.0767](https://doi.org/10.1287/trsc.2017.0767)

```bibtex
@article{P0459,
  author = {Ulmer, Marlin W. and Goodson, Justin C. and Mattfeld, Dirk C. and Hennig, Marco},
  title = {{Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests}},
  journal = {Transportation Science},
  year = {2019},
  volume = {53},
  number = {1},
  pages = {185--202},
  doi = {10.1287/trsc.2017.0767},
  url = {https://doi.org/10.1287/trsc.2017.0767}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2017.0767) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2017.0767) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2017.0767) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 100 × 190, 103 × 197, 105 × 201 variables × constraints, respectively (reachable-state model for one vehicle).

In all ten instances, service at the current location occurs on departure. Waiting preserves both old and newly accepted assignments. The vehicle can return to the depot once service at the current location leaves no other outstanding assignment. Its first such return ends the day, with no terminal arrivals.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Use Python 3.10 or later. Solving with Gurobi requires a valid license.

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

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `variables`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 单车服务请求接受、路径选择与等待决策问题

[English](#english) · [简体中文](#chinese)

**P0459** · 仓储、物流、供应链

**论文原名：** Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

一辆车在完成已有承诺并按时回库的前提下，随请求到达决定接单、下一站与等待，以提高期望服务请求数。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 3 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 3 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 3 页](assets/mathematical_model_zh/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

一辆服务车从车场出发，须完成出车前已预约的服务。工作日内还会在不同地点陆续出现新请求，司机可当场接受或拒绝，并决定下一站或原地等候。每个接受的请求都必须兑现，因此司机每次决策都要留出完成全部承诺并按时回场的时间，使期望能接下并完成的新请求数最多。
<!-- benchmark:scenario-summary:end -->


同一辆车必须先服务已承诺的客户；在首次到达时，它会同时获知来自两个区域的具体新地址，再决定接受哪些请求并按时回库。三个大实例有 1,000,000、1,002,001 和 1,004,004 种有正概率的地址组合。每种组合对应原 Bellman 线性规划中的一个独立可达状态和至少一条行动约束。在相同道路行程数据下可重标地址后，Gurobi 求解等价的双目标 Bellman 规划。校验器逐个重算所有地址组合的可服务数并核查原始可行行动。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Ulmer, Marlin W.; Goodson, Justin C.; Mattfeld, Dirk C.; Hennig, Marco. (2019). Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests. Transportation Science, 53(1), 185–202. [DOI: 10.1287/trsc.2017.0767](https://doi.org/10.1287/trsc.2017.0767)

```bibtex
@article{P0459,
  author = {Ulmer, Marlin W. and Goodson, Justin C. and Mattfeld, Dirk C. and Hennig, Marco},
  title = {{Offline–Online Approximate Dynamic Programming for Dynamic Vehicle Routing with Stochastic Requests}},
  journal = {Transportation Science},
  year = {2019},
  volume = {53},
  number = {1},
  pages = {185--202},
  doi = {10.1287/trsc.2017.0767},
  url = {https://doi.org/10.1287/trsc.2017.0767}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2017.0767) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2017.0767) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2017.0767) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 100 × 190, 103 × 197, 105 × 201（单车订单决策的可达状态模型）。

十个样例统一采用离开当前位置时完成服务的约定。等候期间保留已有和刚接下的任务，只有服务完当前位置且无其他任务时才可回场。首次空任务回场即结束工作日，终止时没有新请求。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Python 3.10 或更高版本。使用 Gurobi 求解需要有效许可证。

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

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `variables`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
