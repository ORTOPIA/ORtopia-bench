<a name="english"></a>

# Inventory Sales Pricing

[English](#english) · [简体中文](#chinese)

**P0445** · Finance and Business

**Source paper:** Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons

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

A firm sells a fixed inventory before a deadline, adjusting prices in response to observed sales and optionally shutting demand off. Customer purchases arrive randomly at a rate that depends on price. Each sale reduces stock, replenishment is unavailable, and sales must stop when inventory runs out. Unsold units have no value at the deadline. The firm uses only information already observed to balance current revenue per unit, the pace of sales, and future opportunities for remaining stock, maximizing expected total revenue over the selling period.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gallego, Guillermo; van Ryzin, Garrett. (1994). Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons. Management Science, 40(8), 999–1020. [DOI: 10.1287/mnsc.40.8.999](https://doi.org/10.1287/mnsc.40.8.999)

```bibtex
@article{P0445,
  author = {Gallego, Guillermo and van Ryzin, Garrett},
  title = {{Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons}},
  journal = {Management Science},
  year = {1994},
  volume = {40},
  number = {8},
  pages = {999--1020},
  doi = {10.1287/mnsc.40.8.999},
  url = {https://doi.org/10.1287/mnsc.40.8.999}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.40.8.999) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.40.8.999) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/mnsc.40.8.999)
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

Small instances I001, I002 and I003 contain 103 × 100, 105 × 102, 107 × 104 variables × constraints, respectively.

The complete continuous-time non-anticipating pricing problem and its Hamilton–Jacobi value characterization are retained. Numerical evaluation uses the disclosed exponential-demand family without relabeling the general source model as exponential. A property of optimal intensities is not imposed as a restriction on every admissible policy.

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

The large inputs start with 1,000,000, 1,001,000 and 1,002,000 units of one inventory. They retain the continuous-time exponential demand law and the R3 inventory recurrence. Each term and partial sum is normalized at the full sales horizon to keep coefficients representable. The checker verifies the full recurrence, objective and recovered continuous pricing policy.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 库存商品销售定价问题

[English](#english) · [简体中文](#chinese)

**P0445** · 金融与商业

**论文原名：** Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons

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

销售企业在固定截止时间前出售一批不可补货的库存，根据已经发生的销售动态调整售价，也可以暂时关闭需求。顾客到达具有随机性，需求强度随价格变化；每笔成交都会减少剩余库存，缺货后不能继续销售，截止时未售出的产品没有残值。企业须在可观察的销售历史下作出决定，权衡当前单件收入、成交速度和剩余库存的未来机会，使整个销售期的预期总收入尽可能高。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Gallego, Guillermo; van Ryzin, Garrett. (1994). Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons. Management Science, 40(8), 999–1020. [DOI: 10.1287/mnsc.40.8.999](https://doi.org/10.1287/mnsc.40.8.999)

```bibtex
@article{P0445,
  author = {Gallego, Guillermo and van Ryzin, Garrett},
  title = {{Optimal Dynamic Pricing of Inventories with Stochastic Demand over Finite Horizons}},
  journal = {Management Science},
  year = {1994},
  volume = {40},
  number = {8},
  pages = {999--1020},
  doi = {10.1287/mnsc.40.8.999},
  url = {https://doi.org/10.1287/mnsc.40.8.999}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.40.8.999) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.40.8.999) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/mnsc.40.8.999)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 103 × 100, 105 × 102, 107 × 104。

采用完整连续时间、非预见性定价策略问题及其 Hamilton–Jacobi 价值刻画。数值求解使用已披露的指数需求输入族，不能据此把一般需求模型改称指数需求模型；最优强度的性质不被添加为所有可行策略的约束。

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

大实例使用 100 万、100.1 万与 100.2 万件初始库存，保留连续时间指数需求定价和逐库存水平的 R3 递推。求解器将每项和每个部分和相对满销售期归一化，避免阶乘和指数溢出。验证器检查全体递推、目标值以及从最优销售期恢复的连续定价策略。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
