<a name="english"></a>

# Airline Seat Valuation and Booking-Revenue Estimation

[English](#english) · [简体中文](#chinese)

**P0450** · Aviation, Railways and Maritime Ports

Cross-domain research: Finance and Business.

**Source paper:** An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice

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

An airline estimates the revenue potential of its remaining seats by choosing a base revenue estimate and a value for each seat on each flight leg in every booking period. Given arrival and purchase probabilities describe how customers respond to offered itinerary and fare products. Across every remaining-capacity state and feasible offer set, the estimate must cover current expected fares and estimated future value, with no value after the booking horizon. The objective is to obtain the lowest initial revenue upper bound within this approximation.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhang, Dan; Adelman, Daniel. (2009). An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice. Transportation Science, 43(3), 381–394. [DOI: 10.1287/trsc.1090.0262](https://doi.org/10.1287/trsc.1090.0262)

```bibtex
@article{P0450,
  author = {Zhang, Dan and Adelman, Daniel},
  title = {{An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice}},
  journal = {Transportation Science},
  year = {2009},
  volume = {43},
  number = {3},
  pages = {381--394},
  doi = {10.1287/trsc.1090.0262},
  url = {https://doi.org/10.1287/trsc.1090.0262}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.1090.0262) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.1090.0262) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/trsc.1090.0262)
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

Small instances I001, I002 and I003 contain 102 × 1,394, 105 × 1,435, 108 × 1,476 variables × constraints, respectively.

The selected printed D1 contains objective (6), the complete inequality family (7) and fixed terminal coefficients. It optimizes affine coefficients and approximates the original dynamic program rather than exactly reformulating it. Dual P1, experimental monotonicity constraints and unavailable appendix conditions are not imported.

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

Large inputs use one seat over about 500,000 selling periods. Offering both products changes the purchase probabilities from their single-product values. The full native D1 contains every available state-assortment inequality. The published solution stores both affine coefficients for each period.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 航空公司座位估值与订票收益估计问题

[English](#english) · [简体中文](#chinese)

**P0450** · 民航、铁路与海运港口

跨领域研究：金融与商业。

**论文原名：** An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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

航空公司希望评估订票期内剩余座位的收益潜力，为每个时段选择基础收益估计和各航段单个座位的估计价值。顾客是否到达、购买哪种行程与票价产品，取决于给定的到达和选择概率。估值须覆盖所有余座状态和容量允许的售票组合，使当前估计足以涵盖当期期望票款与后续座位价值，订票期结束后的价值归零。目标是在这些要求下压低初始收益估计上界，为座位资源的经营评价提供依据。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhang, Dan; Adelman, Daniel. (2009). An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice. Transportation Science, 43(3), 381–394. [DOI: 10.1287/trsc.1090.0262](https://doi.org/10.1287/trsc.1090.0262)

```bibtex
@article{P0450,
  author = {Zhang, Dan and Adelman, Daniel},
  title = {{An Approximate Dynamic Programming Approach to Network Revenue Management with Customer Choice}},
  journal = {Transportation Science},
  year = {2009},
  volume = {43},
  number = {3},
  pages = {381--394},
  doi = {10.1287/trsc.1090.0262},
  url = {https://doi.org/10.1287/trsc.1090.0262}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.1090.0262) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.1090.0262) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/trsc.1090.0262)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 102 × 1,394, 105 × 1,435, 108 × 1,476。

采用印刷 D1 的目标（6）、完整不等式族（7）与固定终端系数。优化的是仿射系数，模型是原动态规划的近似而非精确改写；不并入对偶 P1、数值实验中的单调性约束或未提供的附录条件。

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

大实例在约 50 万个销售时段内使用同一个座位。两个票价的购买概率随展示的产品组合变化。Gurobi 建立每个状态与产品组合的 D1 不等式，公开解包含每个时段的截距与资源系数。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
