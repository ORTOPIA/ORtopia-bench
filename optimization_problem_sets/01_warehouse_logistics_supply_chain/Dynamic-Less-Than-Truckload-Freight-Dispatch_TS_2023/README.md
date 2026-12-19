<a name="english"></a>

# Choosing daily routes for less-than-truckload freight

[English](#english) · [简体中文](#chinese)

**P0460** · Warehousing, Logistics and Supply Chains

**Source paper:** The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The carrier allocates pallets to scheduled terminal movements or overnight holding. Freight reaching the lateness threshold is transferred to a third party under the transition rule.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 4 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 4 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 4 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 4 pages](assets/mathematical_model/page-04.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A less-than-truckload carrier moves pallets on a fixed cyclic trailer schedule. Each day it uses the freight already at its terminals and the available departures to decide which pallets to consolidate and which to hold overnight. New freight appears after dispatch, and a lateness rule sends overdue freight to an outside carrier. The operator chooses load plans within trailer capacities and permitted transfers to maximize discounted net revenue after lateness and outsourcing costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Baubaid, Ahmad; Boland, Natashia; Savelsbergh, Martin. (2023). The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers. Transportation Science, 57(3), 717–740. [DOI: 10.1287/trsc.2022.1190](https://doi.org/10.1287/trsc.2022.1190)

```bibtex
@article{P0460,
  author = {Baubaid, Ahmad and Boland, Natashia and Savelsbergh, Martin},
  title = {{The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers}},
  journal = {Transportation Science},
  year = {2023},
  volume = {57},
  number = {3},
  pages = {717--740},
  doi = {10.1287/trsc.2022.1190},
  url = {https://doi.org/10.1287/trsc.2022.1190}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2022.1190) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2022.1190) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2022.1190) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 100 × 1,568, 112 × 1,594, 120 × 1,788 variables × constraints, respectively (reachable inventory states and their feasible dispatch actions).

The instances have 3 to 5 terminals and cycles of 3 to 4 days. A daily joint freight manifest has up to four possible outcomes with at most four pallets each. All dispatch actions together must generate at most 128 reachable states, and freight must clear before its next release.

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

One scheduled departure serves a 23-, 24- or 25-day calendar with 20 potential shipments. Every nonempty pending set on the final day admits a real shipping or outsourcing choice. Full Bellman backward induction computes each action and the initial value. Each case has at least 1,048,575 direct decision variables.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `variables`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 为零担货运选择每日运输路线

[English](#english) · [简体中文](#chinese)

**P0460** · 仓储、物流、供应链

**论文原名：** The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

承运人按周期班次和当前库存分配托盘，决定继续转运或留站；触及迟到阈值的货物按规则转交第三方。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

零担承运人在按固定周期运行的挂车网络上转运托盘。每天装车前，承运人根据各站现有货物和当日班次，决定哪些托盘拼车转运、哪些留站过夜。新到货物在发车后揭晓，超过规定延误界限的货物须外包运输。承运人在班次运力和允许中转点范围内安排发运，使扣除延误罚金与外包费用后的长期折现净收益最大。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Baubaid, Ahmad; Boland, Natashia; Savelsbergh, Martin. (2023). The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers. Transportation Science, 57(3), 717–740. [DOI: 10.1287/trsc.2022.1190](https://doi.org/10.1287/trsc.2022.1190)

```bibtex
@article{P0460,
  author = {Baubaid, Ahmad and Boland, Natashia and Savelsbergh, Martin},
  title = {{The Dynamic Freight Routing Problem for Less-Than-Truckload Carriers}},
  journal = {Transportation Science},
  year = {2023},
  volume = {57},
  number = {3},
  pages = {717--740},
  doi = {10.1287/trsc.2022.1190},
  url = {https://doi.org/10.1287/trsc.2022.1190}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2022.1190) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2022.1190) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2022.1190) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 100 × 1,568, 112 × 1,594, 120 × 1,788（可达库存状态及逐状态调度约束）。

样例有 3 至 5 个站点，班次周期为 3 至 4 天。每日联合到货至多有四种结果，每种至多四个托盘。对全部可行发运动作展开后至多有 128 个状态，并要求同批货物在下次释放前清空。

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

同一班次在最后一天承运。三个运营日历分别长 23、24、25 天，20 批货物先后到达。末日每个非空待运集合都允许选择装运或外包。求解器用完整的贝尔曼反推计算各个集合的选择及初始价值。每例至少有 1,048,575 个直接决策变量。

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `variables`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
