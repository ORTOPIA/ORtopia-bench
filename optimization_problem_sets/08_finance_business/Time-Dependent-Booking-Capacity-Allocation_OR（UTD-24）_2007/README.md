<a name="english"></a>

# Dynamic Valuation of Limited Resources and Revenue Allocation to Customer Requests

[English](#english) · [简体中文](#chinese)

**P0448** · Finance and Business

**Source paper:** Dynamic Bid Prices in Revenue Management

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

A revenue manager evaluates limited resources serving customer classes that arrive randomly over a finite selling horizon. One decision assigns probability shares to resource states and feasible acceptance plans, maximizing approximate revenue while balancing expected resource quantities between periods. A separate decision estimates a base value and a value per resource unit in each period. These estimates must cover current revenue and subsequent resource value, while minimizing the initial valuation. Both evaluations use capacity-feasible acceptance plans and zero value after sales end to assess the resources' revenue potential.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Adelman, Daniel. (2007). Dynamic Bid Prices in Revenue Management. Operations Research, 55(4), 647–661. [DOI: 10.1287/opre.1060.0368](https://doi.org/10.1287/opre.1060.0368)

```bibtex
@article{P0448,
  author = {Adelman, Daniel},
  title = {{Dynamic Bid Prices in Revenue Management}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {4},
  pages = {647--661},
  doi = {10.1287/opre.1060.0368},
  url = {https://doi.org/10.1287/opre.1060.0368}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1060.0368) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1060.0368) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0368)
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

Small instances I001, I002 and I003 contain 1,361 × 102, 1,402 × 105, 1,443 × 108 variables × constraints, respectively (complete booking-capacity model).

The complete normalized P1 and paired D1 are separate linear programs, with their own objectives and constraints checked. Their primal–dual relationship does not make the affine value approximation identical to the original dynamic program. Experimental monotonicity or additional bid-price sign restrictions are not added.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is the published journal article.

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

Large inputs have about 500,000 booking periods and two fare classes competing for the same unit of inventory. The full P1 and D1 are solved under one 3600-second budget. The checker reconstructs state-action occupancy and checks every dual offer inequality.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 有限资源的动态估值与客户请求收益分配

[English](#english) · [简体中文](#chinese)

**P0448** · 金融与商业

**论文原名：** Dynamic Bid Prices in Revenue Management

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

收益管理运营者面对逐期随机到达的不同类别客户，评估有限资源在销售期内能够带来的收入。第一项决策为各期资源状态和可行接受方案分配概率份额，在资源数量的期望衔接下提高近似总收入。另一项独立决策估计每期的基础价值及每单位资源价值，要求估值覆盖当前收入与后续资源价值，并尽量压低初始估值。两种方式共同评估资源的收益潜力，接受方案须满足对应状态的容量要求，销售结束后的价值归零。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Adelman, Daniel. (2007). Dynamic Bid Prices in Revenue Management. Operations Research, 55(4), 647–661. [DOI: 10.1287/opre.1060.0368](https://doi.org/10.1287/opre.1060.0368)

```bibtex
@article{P0448,
  author = {Adelman, Daniel},
  title = {{Dynamic Bid Prices in Revenue Management}},
  journal = {Operations Research},
  year = {2007},
  volume = {55},
  number = {4},
  pages = {647--661},
  doi = {10.1287/opre.1060.0368},
  url = {https://doi.org/10.1287/opre.1060.0368}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1060.0368) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1060.0368) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/opre.1060.0368)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 1,361 × 102, 1,402 × 105, 1,443 × 108（完整订舱配额模型）。

采用完整规范化 P1 与配对 D1 两个线性规划，分别检查各自目标和约束。两者的原对偶关系不意味着仿射价值近似与原动态规划完全等价；不加入实验性单调性限制或额外竞价符号限制。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为正式期刊版本。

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

大实例以 50 万个订票时段扩展单个库存，两个请求类别竞争同一份资源。参考程序分别建立完整 P1 与 D1，两个优化共用 3600 秒。独立检查器重建各时段的状态质量，并检查每一种报价对应的对偶不等式。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
