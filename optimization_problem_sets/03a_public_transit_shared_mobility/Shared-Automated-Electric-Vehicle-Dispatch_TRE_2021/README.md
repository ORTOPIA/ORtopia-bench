<a name="english"></a>

# Shared Automated Electric Vehicle Dispatch and Customer Assignment

[English](#english) · [简体中文](#chinese)

**P0451** · Public Transit and Shared Mobility

**Source paper:** A Real-Time Dispatching Strategy for Shared Automated Electric Vehicles with Performance Guarantees

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 2 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 2 pages](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A shared automated electric-vehicle operator chooses vehicle-to-customer-node assignments at a single decision time, using observed waiting times and a complete table of estimated dispatch durations. Each customer node represents a geographic zone and charge level; dispatch duration can include charging needed before pickup. Each vehicle can serve at most one node, and each node can receive at most one vehicle, while unmatched vehicles and nodes are allowed. The objective balances weighted dispatch duration against the benefit of serving customers who have waited longer.
<!-- benchmark:scenario-summary:end -->


The large cases have 500,000, 500,001 and 500,002 vehicles, with an equal number of waiting customers. All vehicles and customers share one dispatch epoch. A nonlocal dispatch costs more than its waiting benefit, so only three local matches per vehicle can be optimal. The Gurobi model has 3n binary variables and 2n constraints.

`python generator.py --scale large --output-dir generated --seed 20261117`

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Li, Li; Pantelidis, Theodoros; Chow, Joseph Y.J.; Jabari, Saif Eddin. (2021). A real-time dispatching strategy for shared automated electric vehicles with performance guarantees. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102392. [DOI: 10.1016/j.tre.2021.102392](https://doi.org/10.1016/j.tre.2021.102392)

```bibtex
@article{P0451,
  author = {Li, Li and Pantelidis, Theodoros and Chow, Joseph Y.J. and Jabari, Saif Eddin},
  title = {{A real-time dispatching strategy for shared automated electric vehicles with performance guarantees}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102392},
  doi = {10.1016/j.tre.2021.102392},
  url = {https://doi.org/10.1016/j.tre.2021.102392}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2021.102392) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2021.102392) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S1366554521001599)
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

Small instances I001, I002 and I003 contain 2,312 × 102, 2,312 × 102, 2,312 × 102 variables × constraints, respectively.

The complete one-epoch binary assignment problem (3)–(6) is retained. Charging and routing enter through supplied dispatch costs, without new battery scheduling, rebalancing or future-queue decisions. The gap between idle-vehicle graph prose and the printed all-node indices remains disclosed, without hidden forbidden-arc or empty-node zero fixing.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is accepted preprint arXiv:2006.15615v3 (June 8, 2021). The reference on this page identifies the corresponding published article.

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

# 共享自动驾驶电动汽车派车与顾客指派问题

[English](#english) · [简体中文](#chinese)

**P0451** · 公交与共享出行运营

**论文原名：** A Real-Time Dispatching Strategy for Shared Automated Electric Vehicles with Performance Guarantees

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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

共享自动驾驶电动车运营方在单个决策时刻，根据顾客已经等待的时间和完整的预计派车时长表，选择车辆与顾客节点的配对。每个节点代表一个地理分区和电量等级，派车时长可以包含接客前必要的充电时间。每辆车最多匹配一个节点，每个节点最多获得一辆车，也允许部分车辆或节点不匹配。运营方在加权派车时长与服务较长等待顾客的收益之间权衡，选择本次综合评价最低的安排。
<!-- benchmark:scenario-summary:end -->


大实例分别有 500,000、500,001 和 500,002 辆车，以及等量候车客户。每个调度期覆盖所有车辆和客户。非本地派车成本超过等待收益，最优调度只需保留每辆车的三个本地匹配。Gurobi 求解的三个模型各有 3n 个二元变量和 2n 条约束。

`python generator.py --scale large --output-dir generated --seed 20261117`

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Li, Li; Pantelidis, Theodoros; Chow, Joseph Y.J.; Jabari, Saif Eddin. (2021). A real-time dispatching strategy for shared automated electric vehicles with performance guarantees. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102392. [DOI: 10.1016/j.tre.2021.102392](https://doi.org/10.1016/j.tre.2021.102392)

```bibtex
@article{P0451,
  author = {Li, Li and Pantelidis, Theodoros and Chow, Joseph Y.J. and Jabari, Saif Eddin},
  title = {{A real-time dispatching strategy for shared automated electric vehicles with performance guarantees}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102392},
  doi = {10.1016/j.tre.2021.102392},
  url = {https://doi.org/10.1016/j.tre.2021.102392}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2021.102392) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2021.102392) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S1366554521001599)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 2,312 × 102, 2,312 × 102, 2,312 × 102。

采用单时点完整二元分配问题（3）—（6）。充电与路线因素通过给定派车代价进入，不新增电池调度、重平衡或未来队列优化。原文图示的空闲车辆范围与印刷全节点索引间的缺口保留披露，不暗加禁用弧或空节点零固定。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 arXiv:2006.15615v3（2021 年 6 月 8 日）已接收预印本；本页引用为对应正式发表论文的书目信息。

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
