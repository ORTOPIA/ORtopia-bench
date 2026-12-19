<a name="english"></a>

# Ghost-Kitchen Preparation Scheduling and Meal Delivery Planning Problem

[English](#english) · [简体中文](#chinese)

**P0461** · Warehousing, Logistics and Supply Chains

Cross-domain research: Industrial Production and Scheduling.

**Source paper:** The Restaurant Meal Delivery Problem with Ghost Kitchens

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

Dedicated cooks prepare observed orders, and the shared fleet departs after preparation. Cooking and delivery are coordinated with freshness, vehicle returns, and delivery delay.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 7 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 7 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 7 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 7 pages](assets/mathematical_model/page-04.svg)

![Mathematical model, page 5 of 7 pages](assets/mathematical_model/page-05.svg)

![Mathematical model, page 6 of 7 pages](assets/mathematical_model/page-06.svg)

![Mathematical model, page 7 of 7 pages](assets/mathematical_model/page-07.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A ghost kitchen has cooks dedicated to particular food types and a shared delivery fleet. As orders arrive, the dispatcher can revise preparation and delivery plans while preserving work already started. A vehicle can collect only prepared meals and must deliver them within their freshness limits. The dispatcher coordinates cooking starts, vehicle trips and departure times to minimize the expected cumulative increase in delay as plans are updated.
<!-- benchmark:scenario-summary:end -->


The same kitchen, two cooks and two delivery vans serve every scenario. The first two orders can be observed before the early cooking commitment. Later orders have distinct delivery addresses and food types. For each realized order, vehicle and possible dispatch period in a positive-probability history, the original model includes a dispatch binary and a separate vehicle-return inequality A6. This gives at least 1,122,448, 1,148,160, 1,174,000 variables and as many constraints, respectively. Late orders with identical scheduling and travel data can share a contingent schedule. Gurobi solves the coupled early commitments and recourse schedules. The checker replays all addressed orders and verifies the optimum with an independent clock-forward dynamic program.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Neria, Gal; Hildebrandt, Florentin D.; Tzur, Michal; Ulmer, Marlin W. (2025). The Restaurant Meal Delivery Problem with Ghost Kitchens. Transportation Science, 59(2), 433–450. [DOI: 10.1287/trsc.2024.0510](https://doi.org/10.1287/trsc.2024.0510)

```bibtex
@article{P0461,
  author = {Neria, Gal and Hildebrandt, Florentin D. and Tzur, Michal and Ulmer, Marlin W.},
  title = {{The Restaurant Meal Delivery Problem with Ghost Kitchens}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {2},
  pages = {433--450},
  doi = {10.1287/trsc.2024.0510},
  url = {https://doi.org/10.1287/trsc.2024.0510}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2024.0510) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2024.0510) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0510) · [Paper PDF](paper.pdf)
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

The instances have two dedicated cooks, two vehicles and unit preparation times. Orders are revealed in two waves on a binary history tree of depth 2 to 4, and order capture ends before period two. Travel times and freshness limits require each order to leave in its completion period.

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

# 幽灵厨房备餐排程与餐品配送规划问题

[English](#english) · [简体中文](#chinese)

**P0461** · 仓储、物流、供应链

跨领域研究：工业生产、作业调度。

**论文原名：** The Restaurant Meal Delivery Problem with Ghost Kitchens

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

专属厨师根据已到订单备餐，共享车队在餐品完成后出发；备餐与配送协同安排，同时考虑新鲜度、车辆返回和送达延误。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 8 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 8 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 8 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 8 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 8 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 8 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 8 页](assets/mathematical_model_zh/page-07.svg)

![数学模型，第 8 页，共 8 页](assets/mathematical_model_zh/page-08.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

共享厨房为不同餐品配备专门厨师，做好的餐食由同一支车队配送。新订单陆续揭晓，调度员可调整尚未开始的备餐与送餐计划，同时必须保留已经开工的安排。车辆只能带走已做好的餐食，并须在保鲜时限内送达。调度员协调厨师开工、车次和发车时间，使历次计划调整带来的期望累计延误增量最小。
<!-- benchmark:scenario-summary:end -->


三例均在同一间厨房安排两名厨师和两辆送餐车。前两笔订单在第一期排餐时可见，后续订单的地址和菜品有多种可能。每个有正概率的订单历史均有专属的派车决策和车辆返回时间约束 A6。仅计各历史中每笔实际订单、每辆车和每个可派车时段，三例变量及约束分别至少为 1,122,448, 1,148,160, 1,174,000 个。相同时序、菜品和往返时间的晚到订单可以共用一份条件排餐方案。Gurobi 联合优化所有早期备餐承诺及条件方案，独立检查器恢复全部地址并用时钟动态规划复核最优值。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Neria, Gal; Hildebrandt, Florentin D.; Tzur, Michal; Ulmer, Marlin W. (2025). The Restaurant Meal Delivery Problem with Ghost Kitchens. Transportation Science, 59(2), 433–450. [DOI: 10.1287/trsc.2024.0510](https://doi.org/10.1287/trsc.2024.0510)

```bibtex
@article{P0461,
  author = {Neria, Gal and Hildebrandt, Florentin D. and Tzur, Michal and Ulmer, Marlin W.},
  title = {{The Restaurant Meal Delivery Problem with Ghost Kitchens}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {2},
  pages = {433--450},
  doi = {10.1287/trsc.2024.0510},
  url = {https://doi.org/10.1287/trsc.2024.0510}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2024.0510) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2024.0510) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/trsc.2024.0510) · [论文 PDF](paper.pdf)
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

样例采用两名专职厨师、两辆车和单位备餐时间。订单按两波揭晓，历史构成深度为 2 至 4 的二叉树，第二期前结束接单。行程与保鲜参数使每份订单必须在备餐完成当期发车。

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
