<a name="english"></a>

# Machine Assignment and Scheduling with Uncertain Processing Times

[English](#english) · [简体中文](#chinese)

**P0079** · Industrial Production and Scheduling

**Source paper:** Stochastic Planning and Scheduling with Logic-Based Benders Decomposition

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0079 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0079 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A production planner assigns each job to a machine before its processing-time scenario is known, then chooses scenario-specific start times. Machine assignments remain unchanged across scenarios, and each job must start after release and continue without interruption. A machine’s limit applies to simultaneous resource consumption, so multiple jobs may run together when capacity permits. The planner seeks to minimize the scenario-weighted time required to finish all jobs while satisfying these assignment, timing, and capacity requirements.
<!-- benchmark:scenario-summary:end -->


The three large instances have 10,001, 10,002 and 10,003 distinct positive-probability processing-time scenarios. Jobs receive a shared machine assignment before uncertainty is revealed, then receive an actual start time in each scenario. After capacity and scheduling the other jobs are checked, I001, I002 and I003 have at least 2,400,240, 1,120,224 and 1,120,336 selectable starts.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Elçi, Özgün; Hooker, John. (2022). Stochastic Planning and Scheduling with Logic-Based Benders Decomposition. INFORMS Journal on Computing, 34(5), 2428–2442. [DOI: 10.1287/ijoc.2022.1184](https://doi.org/10.1287/ijoc.2022.1184)

```bibtex
@article{P0079,
  author = {El{\c{c}}i, {\"{O}}zg{\"{u}}n and Hooker, John},
  title = {{Stochastic Planning and Scheduling with Logic-Based Benders Decomposition}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {5},
  pages = {2428--2442},
  doi = {10.1287/ijoc.2022.1184},
  url = {https://doi.org/10.1287/ijoc.2022.1184}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2022.1184) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2022.1184)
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

# 加工时间不确定时的机器指派与作业排程

[English](#english) · [简体中文](#chinese)

**P0079** · 工业生产、作业调度

**论文原名：** Stochastic Planning and Scheduling with Logic-Based Benders Decomposition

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

生产计划人员需要在加工时间尚不确定时，先为每个作业确定一台机器；不同加工情景出现后，再分别安排作业开始时间。机器指派不能随情景改变，作业必须等到释放后开始，并连续加工到完成。每台机器限制的是同时加工所消耗的资源总量，因此资源允许时可以并行处理作业。计划希望在各情景权重下，尽可能降低全部作业的预计完工时间。
<!-- benchmark:scenario-summary:end -->


三个大实例分别有 10,001、10,002、10,003 个正概率且时长不同的生产情景。开工前先给所有情景共同分配机器，观察时长后为每个作业选择开工时刻。考虑机器容量及其他作业能否排入时域后，I001、I002、I003 分别至少有 2,400,240、1,120,224、1,120,336 个可行的开工选择。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Elçi, Özgün; Hooker, John. (2022). Stochastic Planning and Scheduling with Logic-Based Benders Decomposition. INFORMS Journal on Computing, 34(5), 2428–2442. [DOI: 10.1287/ijoc.2022.1184](https://doi.org/10.1287/ijoc.2022.1184)

```bibtex
@article{P0079,
  author = {El{\c{c}}i, {\"{O}}zg{\"{u}}n and Hooker, John},
  title = {{Stochastic Planning and Scheduling with Logic-Based Benders Decomposition}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {5},
  pages = {2428--2442},
  doi = {10.1287/ijoc.2022.1184},
  url = {https://doi.org/10.1287/ijoc.2022.1184}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2022.1184) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2022.1184)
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
