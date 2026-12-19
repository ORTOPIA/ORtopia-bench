<a name="english"></a>

# Staged Resource Decisions as Information Is Revealed

[English](#english) · [简体中文](#chinese)

**P0082** · General Optimization and Network Modeling

**Source paper:** Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0082 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0082 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An organization makes resource decisions over several stages as uncertain information is gradually revealed. Each decision may use only the history observed so far; identical histories must lead to identical actions regardless of future outcomes. Current resource requirements, the specific restrictions on resource choices, and exact links to the previous stage’s state must all be satisfied. Using the specified joint distribution, which need not assume independent stages, the organization seeks to minimize expected total cost over the complete planning horizon.
<!-- benchmark:scenario-summary:end -->


Each large instance has 17 stages and a binary scenario tree with 131,071 observed histories. Each history at stage t, starting from zero, has t+3 integer resource allocations. The original model has 2,359,295 variables and 2,359,295 constraints. Both child balances use the parent’s total allocation, and one decision is submitted for each observed history. Feasible integer exchanges establish that at least 1,580,868, 1,579,428 and 1,581,458 actual allocations can change in the respective instances. Gurobi solves the full tree and reports a feasible policy, a global lower bound and the relative gap.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Daryalal, Maryam; Bodur, Merve; Luedtke, James R. (2024). Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming. Operations Research, 72(2), 717–737. [DOI: 10.1287/opre.2022.2366](https://doi.org/10.1287/opre.2022.2366)

```bibtex
@article{P0082,
  author = {Daryalal, Maryam and Bodur, Merve and Luedtke, James R.},
  title = {{Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {2},
  pages = {717--737},
  doi = {10.1287/opre.2022.2366},
  url = {https://doi.org/10.1287/opre.2022.2366}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2022.2366) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2022.2366)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 随信息逐步揭示的分阶段资源决策

[English](#english) · [简体中文](#chinese)

**P0082** · 通用优化与网络建模

**论文原名：** Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0082 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

一个组织需要在不确定信息逐步揭示的过程中，连续多个阶段安排资源。每次决策只能使用当时已经观察到的信息，相同历史下不能因为未来不同而提前采取不同选择。各阶段既要满足当前资源要求，也要与上一阶段的资源状态准确衔接，并遵守具体资源安排的限制。组织依据完整的联合不确定性描述，尽量降低全部阶段的预期总费用。
<!-- benchmark:scenario-summary:end -->


三个大实例各有 17 个决策阶段和一棵含 131,071 个观测历史的二叉情景树。阶段编号从 0 开始，每个第 t 阶段的历史有 t+3 个整数资源分配量，共 2,359,295 个原始变量和同样多的原始约束。每个节点的分配总量进入两个子节点的状态平衡，同一历史只提交一次决策。通过逐项整数组合调整并核对可行性，三个实例分别证明至少 1,580,868、1,579,428、1,581,458 个分配量可以改变。Gurobi 在完整情景树上求解并给出可行政策、全树下界与相对间隙。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Daryalal, Maryam; Bodur, Merve; Luedtke, James R. (2024). Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming. Operations Research, 72(2), 717–737. [DOI: 10.1287/opre.2022.2366](https://doi.org/10.1287/opre.2022.2366)

```bibtex
@article{P0082,
  author = {Daryalal, Maryam and Bodur, Merve and Luedtke, James R.},
  title = {{Lagrangian Dual Decision Rules for Multistage Stochastic Mixed-Integer Programming}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {2},
  pages = {717--737},
  doi = {10.1287/opre.2022.2366},
  url = {https://doi.org/10.1287/opre.2022.2366}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.2366) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.2366)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
