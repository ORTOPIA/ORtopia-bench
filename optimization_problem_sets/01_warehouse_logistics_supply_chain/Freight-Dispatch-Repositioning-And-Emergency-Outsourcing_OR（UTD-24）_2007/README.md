<a name="english"></a>

# Fleet Loaded-Movement and Empty-Repositioning Decisions

[English](#english) · [简体中文](#chinese)

**P0449** · Warehousing, Logistics and Supply Chains

**Source paper:** Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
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

A transport operator manages a fixed fleet of one vehicle type. Each period, it observes vehicle locations and current loads, then assigns vehicles to loaded trips, empty repositioning, or remaining at their location. Loaded movements cannot exceed observed loads; uncovered freight immediately goes to an emergency subcontractor. All vehicles must be assigned, and their destinations determine next period's fleet distribution. Without future load information, the operator minimizes current dispatch cost plus a supplied approximation of subsequent fleet costs, then records actual operating costs along the resulting sequence.
<!-- benchmark:scenario-summary:end -->


The three large cases have 1,000, 1,001 and 1,002 freight terminals, one initial vehicle per terminal, and four, five and six consecutive dispatch periods. Every ordered terminal pair supports empty and loaded movements. Arrival totals determine the continuation cost. A single full stage has 3,001,000, 3,007,004 and 3,013,014 variables, respectively, with 1,003,000, 1,005,004 and 1,007,010 constraints. Gurobi solves each stage after eliminating strictly dominated remote moves and unused continuation segments. The independent checker visits every freight lane, matches the feasible stage cost to a full-model dual bound and verifies the cumulative realized dispatch cost.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Topaloglu, Huseyin; Powell, Warren B. (2007). Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming. Operations Research, 55(2), 319–331. [DOI: 10.1287/opre.1060.0347](https://doi.org/10.1287/opre.1060.0347)

```bibtex
@article{P0449,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {2},
  pages = {319--331},
  doi = {10.1287/opre.1060.0347},
  url = {https://doi.org/10.1287/opre.1060.0347}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1060.0347) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1060.0347) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0347)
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

Small instances I001, I002 and I003 contain 148 × 108, 148 × 108, 148 × 108 variables × constraints, respectively (each original freight-dispatch stage).

The selected model executes stage problems (11)–(17) under a supplied policy through recursion (18), without policy training or perfect-information horizon optimization. Each native stage objective includes continuation value; the reported trajectory cost sums actual dispatch costs only. Terminal approximation data must be explicit rather than silently replacing the source omission by zero.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is an author manuscript recording acceptance in February 2006. The reference on this page gives the 2007 publication.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 车队载货运输与空车调拨决策问题

[English](#english) · [简体中文](#chinese)

**P0449** · 仓储、物流、供应链

**论文原名：** Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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

运输运营商管理单一车型的固定车队，每期观察各地车辆和当期货量后，决定载货运输、空车调拨或留在原地的数量。载货不能超过已知货量，未承运货物立即交给应急分包商，车辆在下一期抵达并形成新的分布。所有可用车辆都须得到安排，不能提前使用未来货量信息。运营商依据预先给定的未来车辆配置成本估计，逐期选择使即时调度成本与估计后续成本之和最低的安排，并记录实际发生的运输成本。
<!-- benchmark:scenario-summary:end -->


三个大实例分别使用 1,000、1,001 和 1,002 个货运站，初始每站一辆车，连续调配 4、5 和 6 期。任意起终点均可空驶或承运，各站根据到车数计入后续价值。单期原模型分别有 3,001,000、3,007,004 和 3,013,014 个变量，以及 1,003,000、1,005,004 和 1,007,010 条约束。Gurobi 在移除可严格证明成本过高的远程调配和未使用的后续价值分段后依次求解。独立检查器遍历全网各线路，比较可行解与完整模型的整数对偶下界，并复算累计调配成本。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Topaloglu, Huseyin; Powell, Warren B. (2007). Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming. Operations Research, 55(2), 319–331. [DOI: 10.1287/opre.1060.0347](https://doi.org/10.1287/opre.1060.0347)

```bibtex
@article{P0449,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Sensitivity Analysis of a Dynamic Fleet Management Model Using Approximate Dynamic Programming}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {2},
  pages = {319--331},
  doi = {10.1287/opre.1060.0347},
  url = {https://doi.org/10.1287/opre.1060.0347}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1060.0347) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1060.0347) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0347)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 148 × 108, 148 × 108, 148 × 108（每个原调度阶段）。

采用给定策略下（11）—（17）的逐期问题与轨迹递推（18），不训练新策略，也不进行全时域先知优化。各期原生目标包含续期价值，而报告的轨迹总成本只累计实际调度成本；终期近似值需由输入明确给出，不能把原文缺失默认补为零。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为作者稿，记载 2006 年 2 月接收；本页引用为 2007 年正式发表信息。

## 生成、求解与检查

以下命令在本题目录运行。默认生成不调用优化器，只有显式指定 `--solve` 才求解。请安装随包源代码所需的依赖；使用 Gurobi 求解须安装 `gurobipy` 并配置有效许可证。

独立质量检查明确拒绝时，生成器会整批更换种子，最多尝试 8 次；清单记录 `requested_seed`、`effective_seed` 和拒绝原因，设置 `--max-generation-attempts 1` 可严格只用给定种子。全部选中实例通过验证后才写入公开输入。

可用以下命令统一安装本批运行依赖；使用 Gurobi 优化还需配置有效许可证。

```shell
python -m pip install gurobipy numpy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
