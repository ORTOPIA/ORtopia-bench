<a name="english"></a>

# Relief Warehouse Opening, Inventory Prepositioning, and Disaster Response Planning

[English](#english) · [简体中文](#chinese)

**P0464** · Emergency Response

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Stochastic optimization models for location and inventory prepositioning of disaster relief supplies

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Warehouses and supplies are chosen before the disaster. Procurement and deliveries then adapt to available stock and road capacity, with a penalty for unmet demand.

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

A relief agency decides which warehouses to open and how much stock to preposition before a disaster. Once conditions are known, it buys and transports supplies according to actual demand, usable inventory, procurement availability and road capacity, accounting for leftover stock and unmet demand. With only support and mean information available in advance, the agency minimizes preparation cost plus the worst-case expected cost of its response.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Shehadeh, Karmel S.; Tucker, Emily L. (2022). Stochastic optimization models for location and inventory prepositioning of disaster relief supplies. Transportation Research Part C: Emerging Technologies, 144, 103871. [DOI: 10.1016/j.trc.2022.103871](https://doi.org/10.1016/j.trc.2022.103871)

```bibtex
@article{P0464,
  author = {Shehadeh, Karmel S. and Tucker, Emily L.},
  title = {{Stochastic optimization models for location and inventory prepositioning of disaster relief supplies}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103871},
  doi = {10.1016/j.trc.2022.103871},
  url = {https://doi.org/10.1016/j.trc.2022.103871}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2022.103871) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2022.103871) · [Elsevier publisher](https://linkinghub.elsevier.com/retrieve/pii/S0968090X22002856) · [Paper PDF](paper.pdf)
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

The instances use the two-stage distributionally robust model and retain the full worst-case response cost. The ten reference plans are checked against the original storage limits and cost coefficients. Their objective values are within 0.000001 of rounding-corrected global lower bounds.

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

One relief depot stocks individually chosen quantities of each commodity under a shared space budget and disaster exposure. The solver uses two joint scenarios with the required marginal moments in the master problem and separates the worst disaster and stock-survival outcomes. It checks the inventory plan and matching bounds. The direct decision counts for I001, I002 and I003 are at least 1,000,020, 1,000,040 and 1,000,060, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `variables`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 救灾仓库开设、物资预置与灾后响应安排问题

[English](#english) · [简体中文](#chinese)

**P0464** · 应急响应

跨领域研究：仓储、物流、供应链。

**论文原名：** Stochastic optimization models for location and inventory prepositioning of disaster relief supplies

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

灾前选择仓库并预置物资，灾后依可用库存和道路容量安排采购与配送，未满足需求计入成本。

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

救援机构在灾前选择开放哪些仓库、各处预置多少物资。灾情揭晓后，机构根据实际需求、完好库存、可采购数量和道路通行能力，安排应急采购与调运，核算剩余库存和未满足需求。灾前只能掌握这些不确定量的取值范围与均值，机构据此选择预置方案，使准备成本与最坏分布下的期望救援成本之和最小。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Shehadeh, Karmel S.; Tucker, Emily L. (2022). Stochastic optimization models for location and inventory prepositioning of disaster relief supplies. Transportation Research Part C: Emerging Technologies, 144, 103871. [DOI: 10.1016/j.trc.2022.103871](https://doi.org/10.1016/j.trc.2022.103871)

```bibtex
@article{P0464,
  author = {Shehadeh, Karmel S. and Tucker, Emily L.},
  title = {{Stochastic optimization models for location and inventory prepositioning of disaster relief supplies}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {144},
  pages = {103871},
  doi = {10.1016/j.trc.2022.103871},
  url = {https://doi.org/10.1016/j.trc.2022.103871}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2022.103871) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2022.103871) · [Elsevier 期刊官网](https://linkinghub.elsevier.com/retrieve/pii/S0968090X22002856) · [论文 PDF](paper.pdf)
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

样例采用两阶段分布鲁棒模型，计算第二阶段成本时须覆盖完整的最坏情形。十个参考方案均按原仓储容量和成本系数核验，其目标值与经舍入修正的全局下界相差不超过 0.000001。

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

一座候选救灾仓库内，各类物资的采购量分别可选，共享总库容和同一场灾害。求解器以两个满足边际矩的联合情形求主问题，再分离最坏灾害及库存损毁情形。原模型的可行库存和上下界分别核对。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,020、1,000,040、1,000,060 个。

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `instance_id`、`objective_value`、`variables`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
