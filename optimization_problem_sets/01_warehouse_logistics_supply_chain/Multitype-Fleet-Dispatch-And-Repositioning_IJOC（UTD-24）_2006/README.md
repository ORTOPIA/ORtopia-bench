<a name="english"></a>

# Fleet Vehicle Assignment and Empty Repositioning

[English](#english) · [简体中文](#chinese)

**P0444** · Warehousing, Logistics and Supply Chains

**Source paper:** Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems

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

A transport operator manages several reusable vehicle types. Each period, it observes current freight demand and vehicle arrivals, then assigns available vehicles to loaded trips or empty repositioning. Loaded assignments cannot exceed observed demand; freight not handled by the owned fleet goes to external carriers. Vehicles remain unavailable until their specified travel times elapse, and vehicle counts must carry consistently between periods. Using current information, the operator chooses a state-dependent dispatch policy to maximize expected incremental profit relative to outsourcing, after accounting for empty-movement costs over the planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Topaloglu, Huseyin; Powell, Warren B. (2006). Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems. INFORMS Journal on Computing, 18(1), 31–42. [DOI: 10.1287/ijoc.1040.0079](https://doi.org/10.1287/ijoc.1040.0079)

```bibtex
@article{P0444,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2006},
  volume = {18},
  number = {1},
  pages = {31--42},
  doi = {10.1287/ijoc.1040.0079},
  url = {https://doi.org/10.1287/ijoc.1040.0079}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.1040.0079) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.1040.0079) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.1040.0079)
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

Customer classes, multiperiod travel and the complete state-dependent Markov policy are retained. Numerical inputs use a finite joint demand law, positive integer travel times and physically realizable inbound resources; the full history expansion does not replace expectations by samples. Source horizon and terminal-notation limitations remain separate from the selected policy model.

The complete model above retains the source qualifications. Public inputs separate mathematical data from construction witnesses and generation-audit metadata. Reference results keep their actual solver status and objective. The checker recomputes model constraints and the submitted objective; it accepts other feasible solutions and does not certify global optimality from a status label.

**Source version:** The attached PDF is an author manuscript whose title page records a February 2004 revision. The reference on this page gives the 2006 publication; its title hyphenation differs slightly from the manuscript.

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

Two vehicle types serve two locations over two periods. The cases have 125,000, 125,001 and 125,002 customer classes. The solver assigns vehicles to individual customers at positive-demand observations and verifies the shared fleet’s revenue bound. The direct decision counts for I001, I002 and I003 are at least 1,000,000, 1,000,008 and 1,000,016, respectively.

<!-- benchmark:standard-submission:start -->
## Standard submissions

Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. The evaluator can use the local checker or `tools/check_added_problems.py`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 车队车辆运输分配与空载调位决策问题

[English](#english) · [简体中文](#chinese)

**P0444** · 仓储、物流、供应链

**论文原名：** Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems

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

运输运营商管理多种类型的可重复使用车辆，每期在观察当期货运需求及在途车况后，为各地可用车辆安排载货运输或空车调拨。载货数量不能超过当期需求，未由自有车队承运的货物交给外部承运商。车辆按既定行程时间到达目的地，途中不能再次使用，调度还须保持各类型车辆数量衔接。运营商据当前信息制定随状态调整的安排，争取在整个计划期内提高相对外包方案的预期增量收益，并计入空驶成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Topaloglu, Huseyin; Powell, Warren B. (2006). Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems. INFORMS Journal on Computing, 18(1), 31–42. [DOI: 10.1287/ijoc.1040.0079](https://doi.org/10.1287/ijoc.1040.0079)

```bibtex
@article{P0444,
  author = {Topaloglu, Huseyin and Powell, Warren B.},
  title = {{Dynamic-Programming Approximations for Stochastic Time-Staged Integer Multicommodity-Flow Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2006},
  volume = {18},
  number = {1},
  pages = {31--42},
  doi = {10.1287/ijoc.1040.0079},
  url = {https://doi.org/10.1287/ijoc.1040.0079}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.1040.0079) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.1040.0079) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.1040.0079)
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

保留客户分类、多期行程与完整状态相关 Markov 策略。数值输入采用有限联合需求律、正整数行程时间和可实现初始在途车辆，完整历史展开不抽样替代原期望。原文时域与终值记号的限制单列，不能把近似值函数或先知式确定性规划当作所选模型。

上方完整模型保留来源限制说明。公开输入将数学数据与构造见证、生成过程审核元数据分离；参考结果保留实际求解状态与目标值。检查器重新计算模型约束和所提交的目标值，允许提交其他可行解，不凭状态标签判定全局最优性。

**来源版本说明：** 所附 PDF 为作者稿，首页记载 2004 年 2 月修订；本页引用为 2006 年正式发表信息。正式题名的连字符用法与附稿略有不同。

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

两个经营期内，两类车辆在两地之间调度。三个实例分别有 125,000、125,001、125,002 类客户。正需求情景下，求解器逐客户分配车辆并核对共享车队的收益界。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,000,000、1,000,008、1,000,016 个。

<!-- benchmark:standard-submission:start -->
## 标准提交

标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。测评端可使用本题检查器或 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
