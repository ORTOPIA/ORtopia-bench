<a name="english"></a>

# Vehicle Route Selection and Partial Delivery Planning Problem

[English](#english) · [简体中文](#chinese)

**P0462** · Warehousing, Logistics and Supply Chains

**Source paper:** Fair Stochastic Vehicle Routing with Partial Deliveries

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Routes meeting the collective-fill-rate threshold are selected before demand is revealed. Limited stock is then allocated as customers are visited; partial deliveries are allowed and each customer belongs to exactly one route.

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

A fleet of identical vehicles leaves a depot to distribute limited stock. The routes are chosen in advance, but each customer’s actual demand is revealed only upon arrival, so partial deliveries are allowed. Every route must meet a collective fill-rate requirement. The dispatcher selects complete depot-to-depot routes that visit each customer exactly once and minimize total transportation cost.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Kinable, Joris; Sluijk, Natasja; Gendreau, Michel; Rei, Walter; Van Woensel, Tom. (2026). Fair Stochastic Vehicle Routing with Partial Deliveries. Transportation Science, 60(2), 264–283. [DOI: 10.1287/trsc.2024.0556](https://doi.org/10.1287/trsc.2024.0556)

```bibtex
@article{P0462,
  author = {Kinable, Joris and Sluijk, Natasja and Gendreau, Michel and Rei, Walter and Van Woensel, Tom},
  title = {{Fair Stochastic Vehicle Routing with Partial Deliveries}},
  journal = {Transportation Science},
  year = {2026},
  volume = {60},
  number = {2},
  pages = {264--283},
  doi = {10.1287/trsc.2024.0556},
  url = {https://doi.org/10.1287/trsc.2024.0556}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2024.0556) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2024.0556) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0556) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 10,000 × 100, 10,404 × 102, 10,816 × 104 variables × constraints, respectively (complete route-cover model for one customer network).

Each large case has at least one million customers. The original fill-rate recursion admits one- and two-stop routes. Neighbouring customers have directional direct tariffs. Other pairs cost the detour through the depot plus a penalty, so serving them separately strictly dominates. Gurobi solves the resulting 3n-column, n-row cover. An independent weighted matching calculation certifies the optimum for the original route set.


The checker uses NetworkX to solve a minimum-cost cover of the admissible singleton and two-customer routes independently.

The ten instances use directed travel costs and independent customer demands with the same two positive possible quantities. Integer and continuous allocations give the same route-length cutoff on these inputs. Verification considers every eligible visit order and recomputes the minimum cost of an exact cover.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Solving the small and large instances requires a valid Gurobi license.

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

Decision fields are `selected_routes`.

- `selected_routes` — List of routes, each containing one-based customer IDs in visit order.

Feasible service-qualified routes form an exact cover; the submitted directed travel cost must attain the recomputed minimum. Every optimum cover is accepted.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 车辆路线选择与部分配送规划问题

[English](#english) · [简体中文](#chinese)

**P0462** · 仓储、物流、供应链

**论文原名：** Fair Stochastic Vehicle Routing with Partial Deliveries

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

先选择达到集体满足率门槛的配送路线，再在需求逐站揭示时分配有限物资；允许部分配送，每位客户仅由一条路线访问。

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

同型车辆从仓库出发，向客户分配有限物资。车队先确定访问路线，到达客户后才知道其实际需求，因而可能只交付部分数量。每条路线都须达到规定的集体需求满足率。调度员从符合服务标准的完整往返路线中选择一组，使每位客户恰好被访问一次，并使总运输成本最低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Kinable, Joris; Sluijk, Natasja; Gendreau, Michel; Rei, Walter; Van Woensel, Tom. (2026). Fair Stochastic Vehicle Routing with Partial Deliveries. Transportation Science, 60(2), 264–283. [DOI: 10.1287/trsc.2024.0556](https://doi.org/10.1287/trsc.2024.0556)

```bibtex
@article{P0462,
  author = {Kinable, Joris and Sluijk, Natasja and Gendreau, Michel and Rei, Walter and Van Woensel, Tom},
  title = {{Fair Stochastic Vehicle Routing with Partial Deliveries}},
  journal = {Transportation Science},
  year = {2026},
  volume = {60},
  number = {2},
  pages = {264--283},
  doi = {10.1287/trsc.2024.0556},
  url = {https://doi.org/10.1287/trsc.2024.0556}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2024.0556) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2024.0556) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0556) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 10,000 × 100, 10,404 × 102, 10,816 × 104（同一客户网络的完整路线覆盖模型）。

三个大实例各有至少一百万名顾客。原有填充率递推只允许单人和双人路线。环上相邻顾客有有向直达费率，其余顾客间的费率等于经仓库绕行再加固定费用。两个单人路线严格优于这种绕行。Gurobi 完整求解保留的 3n 条路线列和 n 条顾客覆盖等式；独立加权匹配复核原问题最优成本。


校验器用 NetworkX 独立求单客户与双客户可行路线的最低覆盖成本。

十个样例采用有向行驶成本，各客户需求独立且均取同样的两个正值。对这些输入，整数与连续交付量给出的合格路线长度界限相同。核验涵盖所有合格访问顺序，并重新计算最小精确覆盖成本。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。求解小实例和大实例需要有效的 Gurobi 许可证。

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

决策字段为 `selected_routes`。

每条路线按访问顺序列出客户编号，编号从 1 开始。

校验器检查提交的路线覆盖、服务水平和有向行驶成本，并验证其达到本例的最优成本。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
