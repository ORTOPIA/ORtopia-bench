<a name="english"></a>

# Resource Allocation and Period Action Planning

[English](#english) · [简体中文](#chinese)

**P0453** · General Optimization and Network Modeling

**Source paper:** Online Stochastic Optimization with Wasserstein-Based Non-stationarity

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

A resource planner jointly selects actions for a finite sequence of periods while coordinating several shared resource budgets. The complete realized sequence of environmental conditions is given, so each action's reward and resource use are determined by those conditions. Every period must use the same allowed action set, and each resource's cumulative consumption must remain within its initial budget. Actions that consume no resources are available. The objective maximizes total realized reward across all periods, providing a full-information benchmark for sequential operations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Jiang, Jiashuo; Li, Xiaocheng; Zhang, Jiawei. (2025). Online Stochastic Optimization with Wasserstein-Based Nonstationarity. Management Science, 71(11), 9104–9122. [DOI: 10.1287/mnsc.2020.03850](https://doi.org/10.1287/mnsc.2020.03850)

```bibtex
@article{P0453,
  author = {Jiang, Jiashuo and Li, Xiaocheng and Zhang, Jiawei},
  title = {{Online Stochastic Optimization with Wasserstein-Based Nonstationarity}},
  journal = {Management Science},
  year = {2025},
  volume = {71},
  number = {11},
  pages = {9104--9122},
  doi = {10.1287/mnsc.2020.03850},
  url = {https://doi.org/10.1287/mnsc.2020.03850}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mnsc.2020.03850) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mnsc.2020.03850) · [INFORMS publisher](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.2020.03850)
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

Small instances I001, I002 and I003 contain 100 × 202, 100 × 202, 100 × 202 variables × constraints, respectively.

The selected model is the complete realized-data PCP offline benchmark over a common compact convex action set. Function and budget conditions are retained; online information restrictions, regret bounds, expectation relaxations and algorithm updates add no constraints here. Zero reward at the zero action is not imposed merely because a later proof invokes it.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is an author manuscript whose title uses “Non-stationarity.” The reference on this page identifies the 2025 publication, titled with “Nonstationarity.” The model remains based on the attached manuscript and is not replaced by this bibliographic addition.

## Generate, solve and check

Run these commands from this problem directory. Generation does not run an optimizer unless `--solve` is specified. Install the dependencies used by the bundled source; optimization with Gurobi requires `gurobipy` and a valid license.

If independent quality checks explicitly reject a batch, the generator changes the seed for the whole batch, with at most 8 attempts. The manifest records `requested_seed`, `effective_seed` and rejection reasons; use `--max-generation-attempts 1` to use only the supplied seed. Public inputs are written only after all selected instances pass validation.

Install the runtime dependencies for this batch with the following command. Gurobi optimization also requires a valid license.

```shell
python -m pip install gurobipy numpy mpmath scipy
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

Large instances have two decisions and four action-domain rows per period and share two budgets over the entire horizon. The default solver groups identical observations. Add --full-matrix to --solve to optimize the original per-period QCP. Large solves use Gurobi, NumPy and SciPy.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 资源分配与各期行动安排问题

[English](#english) · [简体中文](#chinese)

**P0453** · 通用优化与网络建模

**论文原名：** Online Stochastic Optimization with Wasserstein-Based Non-stationarity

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

资源规划者在有限计划期内，为每个时期选择行动，并协调多项资源的使用。各期环境情况的完整实际序列已经给定，行动的收益和资源消耗据此确定，所有时期的安排可以联合考虑。每期选择都须属于同一允许行动范围，各项资源在整个计划期内的累计消耗不能超过各自初始预算，也可以选择不消耗资源的行动。目标是在这些限制下提高全部时期的实际总收益，为逐期运营提供完整信息下的比较基准。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Jiang, Jiashuo; Li, Xiaocheng; Zhang, Jiawei. (2025). Online Stochastic Optimization with Wasserstein-Based Nonstationarity. Management Science, 71(11), 9104–9122. [DOI: 10.1287/mnsc.2020.03850](https://doi.org/10.1287/mnsc.2020.03850)

```bibtex
@article{P0453,
  author = {Jiang, Jiashuo and Li, Xiaocheng and Zhang, Jiawei},
  title = {{Online Stochastic Optimization with Wasserstein-Based Nonstationarity}},
  journal = {Management Science},
  year = {2025},
  volume = {71},
  number = {11},
  pages = {9104--9122},
  doi = {10.1287/mnsc.2020.03850},
  url = {https://doi.org/10.1287/mnsc.2020.03850}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mnsc.2020.03850) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mnsc.2020.03850) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/abs/10.1287/mnsc.2020.03850)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 100 × 202, 100 × 202, 100 × 202。

采用完整已实现数据 PCP 离线基准及共同紧凸行动域。保留所选函数和预算条件；在线信息限制、遗憾界、期望松弛与算法更新不是本问题的额外约束。原文未假定零行动奖励为零，不能因后续证明引用而添加该归一化。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为作者稿，题名使用 “Non-stationarity”；本页引用为 2025 年正式发表论文的书目信息，正式题名使用 “Nonstationarity”。模型仍依据所附稿件，未因补充书目而替换。

## 生成、求解与检查

以下命令在本题目录运行。默认生成不调用优化器，只有显式指定 `--solve` 才求解。请安装随包源代码所需的依赖；使用 Gurobi 求解须安装 `gurobipy` 并配置有效许可证。

独立质量检查明确拒绝时，生成器会整批更换种子，最多尝试 8 次；清单记录 `requested_seed`、`effective_seed` 和拒绝原因，设置 `--max-generation-attempts 1` 可严格只用给定种子。全部选中实例通过验证后才写入公开输入。

可用以下命令统一安装本批运行依赖；使用 Gurobi 优化还需配置有效许可证。

```shell
python -m pip install gurobipy numpy mpmath scipy
```

```shell
python generator.py --output-dir generated --scale all --seed 20261117
python generator.py --output-dir generated_solved --scale small --seed 20261117 --solve
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json --output check_report.json
```

大实例中每个时段有两个行动变量、四条取值域约束，整个时域共用两条资源预算。默认按相同观测归并求解，使用 Gurobi、NumPy 和 SciPy。向 --solve 命令添加 --full-matrix 可加载和求解全部时段的原始模型。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
