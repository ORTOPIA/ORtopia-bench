<a name="english"></a>

# Intermodal Freight Vehicle Assignment, Service Frequency, Pricing, and Cargo Allocation

[English](#english) · [简体中文](#chinese)

**P0443** · Warehousing, Logistics and Supply Chains

Cross-domain research: Finance and Business.

**Source paper:** A choice-driven service network design and pricing including heterogeneous behaviors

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

An intermodal freight operator chooses vehicle assignments, service frequencies, origin-to-destination prices, and freight allocations. Shippers' specified preferences for prices and frequency determine choices between the operator's services and competing alternatives, with all demand allocated across those options. Decisions must respect fleet availability, operating time, frequency limits, capacity on each service leg, and compatible freight paths. Using the given choice and revenue evaluation rules, the operator balances freight revenue against service operating and freight transportation costs to improve the assessed net return.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Nicolet, Adrien; Atasoy, Bilge. (2024). A choice-driven service network design and pricing including heterogeneous behaviors. Transportation Research Part E: Logistics and Transportation Review, 191, Article 103740. [DOI: 10.1016/j.tre.2024.103740](https://doi.org/10.1016/j.tre.2024.103740)

```bibtex
@article{P0443,
  author = {Nicolet, Adrien and Atasoy, Bilge},
  title = {{A choice-driven service network design and pricing including heterogeneous behaviors}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {191},
  pages = {103740},
  doi = {10.1016/j.tre.2024.103740},
  url = {https://doi.org/10.1016/j.tre.2024.103740}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103740) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103740) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S1366554524003314)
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

The selected model is the final deterministic CD-SNDP MILP, including the per-service/type frequency cap (56), with fixed competitor utilities. The selected nonnegative-integer and frequency-bit interpretations are explicit. No general big-M bound absent from the source is claimed; the supplied finite coefficients are checked as given.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is preprint arXiv:2311.15907v1 (November 27, 2023). The reference on this page identifies the corresponding 2024 publication; the model remains based on the attached version.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy scipy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

A circular service calls at 1,001, 1,002 and 1,003 ports. The carrier posts a separate fare for every ordered pair of distinct ports. Shipments compete for capacity on each shared leg. The solver bounds profit across service frequencies and checks the fares and cargo allocations for every market. The direct decision counts for I001, I002 and I003 are at least 1,001,000, 1,003,002 and 1,005,006, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 多式联运货运车辆配置、服务频次、运价与货量分配问题

[English](#english) · [简体中文](#chinese)

**P0443** · 仓储、物流、供应链

跨领域研究：金融与商业。

**论文原名：** A choice-driven service network design and pricing including heterogeneous behaviors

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

联运货运经营者决定各候选服务投入多少车辆、开行多少班次，以及各起讫点之间的运价和货量分配。货主依据给定的价格与班次偏好，在该经营者的服务和竞争者方案之间选择，全部需求均须得到去向安排。经营者受车队规模、可运行时间、班次上限、线路运力及货物路径适配要求限制。目标是按给定的选择与收益评价规则，权衡运价收入、开班支出和承运费用，提高净收益评价值。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Nicolet, Adrien; Atasoy, Bilge. (2024). A choice-driven service network design and pricing including heterogeneous behaviors. Transportation Research Part E: Logistics and Transportation Review, 191, Article 103740. [DOI: 10.1016/j.tre.2024.103740](https://doi.org/10.1016/j.tre.2024.103740)

```bibtex
@article{P0443,
  author = {Nicolet, Adrien and Atasoy, Bilge},
  title = {{A choice-driven service network design and pricing including heterogeneous behaviors}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {191},
  pages = {103740},
  doi = {10.1016/j.tre.2024.103740},
  url = {https://doi.org/10.1016/j.tre.2024.103740}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103740) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103740) · [www.sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S1366554524003314)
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

采用最终确定性 CD-SNDP 混合整数模型及逐服务—车型的频次上限（56），竞争者效用为固定输入。非负整数、对应频次的二进制位域等选定解释已明确披露；原文未给出的通用大 M 界不被宣称已证明，所给有限 M 按实例原值检查。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为 arXiv:2311.15907v1（2023 年 11 月 27 日）预印本；本页引用为对应 2024 年正式发表论文的书目信息，模型仍依据所附版本。

## 生成、求解与检查

以下命令在本题目录运行。默认生成不调用优化器，只有显式指定 `--solve` 才求解。请安装随包源代码所需的依赖；使用 Gurobi 求解须安装 `gurobipy` 并配置有效许可证。

独立质量检查明确拒绝时，生成器会整批更换种子，最多尝试 8 次；清单记录 `requested_seed`、`effective_seed` 和拒绝原因，设置 `--max-generation-attempts 1` 可严格只用给定种子。全部选中实例通过验证后才写入公开输入。

可用以下命令统一安装本批运行依赖；使用 Gurobi 优化还需配置有效许可证。

```shell
python -m pip install gurobipy numpy scipy mpmath
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

一条环线分别串联 1,001、1,002、1,003 个港口。承运人对每一对不同的始发港和目的港单独报价，货物在共同经过的各航段上竞争舱位。求解器比较可行班次的收益界并核对每个市场的报价与配载。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,001,000、1,003,002、1,005,006 个。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
