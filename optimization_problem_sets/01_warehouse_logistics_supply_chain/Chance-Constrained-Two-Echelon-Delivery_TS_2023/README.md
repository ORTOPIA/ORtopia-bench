<a name="english"></a>

# Depot, Satellite, and Customer Delivery Route Selection Problem

[English](#english) · [简体中文](#chinese)

**P0463** · Warehousing, Logistics and Supply Chains

**Source paper:** A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

First-echelon vehicles shuttle between a depot and a satellite. Each second-echelon route returns to its satellite and meets its own capacity chance constraint.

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

Large trucks carry goods from a depot to satellites, where loads transfer directly to smaller vehicles for round trips to customers. Each small vehicle receives its entire load from one truck. Customer demand is uncertain, so the probability that total demand fits the vehicle must meet a threshold on each local route. The operator selects truck routes together with the local routes they supply, covering each customer exactly once at minimum transportation cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sluijk, Natasja; Florio, Alexandre M.; Kinable, Joris; Dellaert, Nico; Van Woensel, Tom. (2023). A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands. Transportation Science, 57(1), 252–272. [DOI: 10.1287/trsc.2022.1162](https://doi.org/10.1287/trsc.2022.1162)

```bibtex
@article{P0463,
  author = {Sluijk, Natasja and Florio, Alexandre M. and Kinable, Joris and Dellaert, Nico and Van Woensel, Tom},
  title = {{A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands}},
  journal = {Transportation Science},
  year = {2023},
  volume = {57},
  number = {1},
  pages = {252--272},
  doi = {10.1287/trsc.2022.1162},
  url = {https://doi.org/10.1287/trsc.2022.1162}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2022.1162) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2022.1162) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2022.1162) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 7,384 × 100, 7,746 × 102, 8,132 × 104 variables × constraints, respectively (complete two-echelon tour-tree cover).

The three large cases have 1,000,000, 1,000,004 and 1,000,008 customers. A common equiprobable weather front moves along the delivery cycle. Each site has demand n in 3n/4+1 consecutive states and 2n otherwise. Adjacent customer pairs meet the 75% service probability exactly. Non-neighbour arc costs equal the base tariff plus the shortest cyclic distance. The complete Gurobi master includes the empty tree, singleton trees and both directions of each admissible pair, yielding 3n+1 binary variables and n+1 constraints.


The checker uses NetworkX to solve a minimum-cost cover of the admissible singleton and two-customer routes independently.

Each instance has one depot, one satellite and a full joint demand law. The small cases have 99, 101 and 103 customers, eight joint demand outcomes and echelon capacities of 8 and 5. The medium and large cases have 4 and 5 customers respectively and capacities of 5 and 2. Every local route must fit its capacity with probability at least 3/4. All choices of the free customer index in the paper’s minimum tour-tree count give the same integer on these inputs.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Use Python 3.10 or later. Solving with Gurobi requires a valid license.

```shell
python -m pip install "gurobipy>=13" numpy scipy networkx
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

Decision fields are `selected_trees`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 配送中心、卫星转运点与客户配送路线选择问题

[English](#english) · [简体中文](#chinese)

**P0463** · 仓储、物流、供应链

**论文原名：** A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

一级车辆往返配送中心和卫星站，二级车辆自卫星站出发并返回。每条二级路线分别满足容量概率门槛。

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

运营商用大车从仓库向中转站集货配送，再由小车从中转站出发服务客户并返回。货物在站内直接换装，每辆小车的一车货均由同一辆大车提供。客户需求有不确定性，每条小车路线的总需求不超过载重的概率须达到规定水平。运营商整体选择大车路线及其配套的小车路线，使每位客户恰好获得一次服务，并使总运输成本最低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Sluijk, Natasja; Florio, Alexandre M.; Kinable, Joris; Dellaert, Nico; Van Woensel, Tom. (2023). A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands. Transportation Science, 57(1), 252–272. [DOI: 10.1287/trsc.2022.1162](https://doi.org/10.1287/trsc.2022.1162)

```bibtex
@article{P0463,
  author = {Sluijk, Natasja and Florio, Alexandre M. and Kinable, Joris and Dellaert, Nico and Van Woensel, Tom},
  title = {{A Chance-Constrained Two-Echelon Vehicle Routing Problem with Stochastic Demands}},
  journal = {Transportation Science},
  year = {2023},
  volume = {57},
  number = {1},
  pages = {252--272},
  doi = {10.1287/trsc.2022.1162},
  url = {https://doi.org/10.1287/trsc.2022.1162}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2022.1162) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2022.1162) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2022.1162) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 7,384 × 100, 7,746 × 102, 8,132 × 104（完整两级路线树覆盖模型）。

三个大实例有 1,000,000、1,000,004 和 1,000,008 位顾客。共同天气状态以等概率沿配送环移动。每位顾客在连续的 3n/4+1 个状态下需求为 n，在其余状态下需求为 2n；相邻顾客的双人路线恰好满足 75% 的服务概率。非相邻客户间边成本为基数加最短环距。每个完整 Gurobi 主问题包含空树、单客户树和相邻两客户的有向树，共 3n+1 个二元变量和 n+1 条约束。


校验器用 NetworkX 独立求单客户与双客户可行路线的最低覆盖成本。

每个实例都有一个仓库、一个中转站及完整联合需求分布。三个小例分别有 99、101、103 位客户，使用八种联合需求结果，大车和小车容量分别为 8 和 5。中型和大型实例分别有 4 和 5 位客户，两级容量分别为 5 和 2，小车路线的容量满足概率须至少为 3/4。样例中，原文最低路线树数量公式的自由客户下标取不同值时，所得整数一致。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Python 3.10 或更高版本。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install "gurobipy>=13" numpy scipy networkx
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

决策字段为 `selected_trees`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
