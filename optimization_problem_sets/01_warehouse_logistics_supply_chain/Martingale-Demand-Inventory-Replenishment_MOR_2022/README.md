<a name="english"></a>

# Inventory Replenishment Policy Selection Problem

[English](#english) · [简体中文](#chinese)

**P0457** · Warehousing, Logistics and Supply Chains

**Source paper:** Distributionally Robust Inventory Control When Demand Is a Martingale

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Replenishment uses past demand before current demand is observed. Stock carries forward and shortages are backlogged, balancing worst-case holding and backorder costs under martingale demand.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An inventory manager replenishes using past demand before observing demand for the current period. Leftover stock carries forward, and unfilled orders remain on backlog. Demand follows a martingale, so the conditional mean of the next demand equals the most recent observation. The manager chooses an order for each possible history, respecting the bounds on demand and post-order inventory while minimizing worst-case expected holding and backorder costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xin, Linwei; Goldberg, David Alan. (2022). Distributionally Robust Inventory Control When Demand Is a Martingale. Mathematics of Operations Research, 47(3), 2387–2414. [DOI: 10.1287/moor.2021.1213](https://doi.org/10.1287/moor.2021.1213)

```bibtex
@article{P0457,
  author = {Xin, Linwei and Goldberg, David Alan},
  title = {{Distributionally Robust Inventory Control When Demand Is a Martingale}},
  journal = {Mathematics of Operations Research},
  year = {2022},
  volume = {47},
  number = {3},
  pages = {2387--2414},
  doi = {10.1287/moor.2021.1213},
  url = {https://doi.org/10.1287/moor.2021.1213}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/moor.2021.1213) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/moor.2021.1213) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/moor.2021.1213) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 708 × 1,102, 3,579 × 5,581, 21,520 × 33,578 variables × constraints, respectively (LP over the extreme martingale laws and their histories).

All three instances cover ten replenishment periods. The retailer can choose a different post-order inventory after each admissible demand history. The solver applies Theorems 3 and 7, exports contingent orders and checks them against the original recursions and exact objective. Each case has at least 1,972,818 direct decision variables.


The instances span 5 to 35 periods and specify the initial inventory independently of the common demand mean. A policy covers every admissible rational demand history. The paper’s policy and value theorems determine the worst-case conditional laws and their supports.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Use Python 3.10 or later. The small instances use Gurobi and require a valid license.

```shell
python -m pip install "gurobipy>=13" numpy scipy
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

Decision fields are `variables`, `objective_exact`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 库存补货策略选择问题

[English](#english) · [简体中文](#chinese)

**P0457** · 仓储、物流、供应链

**论文原名：** Distributionally Robust Inventory Control When Demand Is a Martingale

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

管理者先根据既往需求补货，再面对当期需求；剩余库存结转、缺货形成欠交，并在鞅需求下权衡最坏情形持有和欠交成本。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

库存管理者每期先根据既往需求补货，再观察本期需求。剩余库存结转，未交付的需求留待以后补足。需求随时间变化，但给定当前历史，下一期需求的条件均值等于最近一期实际需求。管理者须为每种可能历史确定补货量，在需求和订货后库存的给定界限内，尽量降低最坏分布下的期望持有与欠交总成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Xin, Linwei; Goldberg, David Alan. (2022). Distributionally Robust Inventory Control When Demand Is a Martingale. Mathematics of Operations Research, 47(3), 2387–2414. [DOI: 10.1287/moor.2021.1213](https://doi.org/10.1287/moor.2021.1213)

```bibtex
@article{P0457,
  author = {Xin, Linwei and Goldberg, David Alan},
  title = {{Distributionally Robust Inventory Control When Demand Is a Martingale}},
  journal = {Mathematics of Operations Research},
  year = {2022},
  volume = {47},
  number = {3},
  pages = {2387--2414},
  doi = {10.1287/moor.2021.1213},
  url = {https://doi.org/10.1287/moor.2021.1213}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/moor.2021.1213) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/moor.2021.1213) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/moor.2021.1213) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 708 × 1,102, 3,579 × 5,581, 21,520 × 33,578（覆盖极端鞅分布及其历史的线性规划）。

三个实例均覆盖十个补货期。在满足鞅需求条件的不同历史上，经营者可以选择不同的补货后库存。求解器应用原文定理 3 和 7，输出条件订货表并用原递推及精确目标值验解。每例至少有 1,972,818 个直接决策变量。


样例跨度为 5 至 35 期，分别给定初始库存与各期共同的需求均值。策略须覆盖所有允许的有理数需求历史，最坏条件分布及其支撑由论文的策略和值函数定理确定。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Python 3.10 或更高版本。小实例使用 Gurobi，需要有效许可证。

```shell
python -m pip install "gurobipy>=13" numpy scipy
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

决策字段为 `variables`、`objective_exact`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
