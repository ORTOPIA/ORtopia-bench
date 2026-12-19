<a name="english"></a>

# Selecting Coverage Actions for Finite Demand Scenarios

[English](#english) · [简体中文](#chinese)

**P0432** · General Optimization and Network Modeling

**Source paper:** Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0432 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A coverage planner selects measures to serve demand scenarios with different probabilities. Each scenario may require several service components simultaneously, and it counts toward the reliability target only when all required components receive sufficient coverage. The planner balances the costs of measures against the required probability of meeting complete scenario demand. The objective is to minimize the total cost of the selected measures while achieving that joint-coverage probability.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language. This paper has been formally published online by the journal (Articles in Advance); volume, issue and page numbers have not yet been assigned.

Lv, Wei; Chen, Wei-Kun; Chen, Yi-Long; Dai, Yu-Hong. (2026). Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1307](https://doi.org/10.1287/ijoc.2025.1307)

```bibtex
@article{P0432,
  author = {Lv, Wei and Chen, Wei-Kun and Chen, Yi-Long and Dai, Yu-Hong},
  title = {{Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1307},
  url = {https://doi.org/10.1287/ijoc.2025.1307}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2025.1307) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2025.1307) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1307)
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

A single action portfolio covers 190,000 to 190,002 components under 570,000 to 570,006 sampled demand scenarios. The generator stores the original coverage rows as sparse indices. Identical scenarios share a decision with their full combined probability. The solver starts with a cost-weighted coverage design and searches the complete integer model. Each released solution was captured from its own Gurobi callback and replayed against the original scenarios. All three searches had a 3,600-second limit and stopped at the shared worker’s 3 GiB memory ceiling. Each solution records the native lower bound and an independently certified component-price lower bound.

---

<a name="chinese"></a>

# 面对有限需求场景选择覆盖措施

[English](#english) · [简体中文](#chinese)

**P0432** · 通用优化与网络建模

**论文原名：** Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

覆盖规划者从一组候选措施中选择投入方案，以应对具有不同发生概率的需求情景。每个情景可能同时需要多个服务组件，只有这些组件都获得足够覆盖时，该情景才可计入满足要求的概率。规划者需要在措施费用与可靠服务水平之间权衡，使满足全部需求的情景概率达到规定门槛。目标是在联合覆盖要求得到满足的前提下，使选择措施的总费用尽可能低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。 本文已由期刊正式在线发表（Articles in Advance），尚未分配卷期页码。

Lv, Wei; Chen, Wei-Kun; Chen, Yi-Long; Dai, Yu-Hong. (2026). Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach. INFORMS Journal on Computing. Advance online publication (Articles in Advance). [DOI: 10.1287/ijoc.2025.1307](https://doi.org/10.1287/ijoc.2025.1307)

```bibtex
@article{P0432,
  author = {Lv, Wei and Chen, Wei-Kun and Chen, Yi-Long and Dai, Yu-Hong},
  title = {{Towards Large-Scale Probabilistic Set Covering Problems: An Efficient Benders Decomposition Approach}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  note = {Advance online publication (Articles in Advance)},
  doi = {10.1287/ijoc.2025.1307},
  url = {https://doi.org/10.1287/ijoc.2025.1307}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2025.1307) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2025.1307) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2025.1307)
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

大实例用同一组行动服务 190,000 至 190,002 个组件和 570,000 至 570,006 个随机需求情景。生成器用稀疏索引保存原始覆盖关系，将要求完全相同的情景共用一个决策并累加其概率。求解器按新增覆盖与成本构造初始行动，再用完整原生整数模型搜索。三个发布解均来自当次 Gurobi 回调，并逐项通过原始情景检查。在 3 GiB 共享作业中，三例均触发内存上限，每例的求解时限为 3,600 秒。解文件分别报告原生下界和独立的组件价格下界。
