<a name="english"></a>

# Daily Security-Constrained Unit Commitment for a Grid Control Center

[English](#english) · [简体中文](#chinese)

**P0078** · Energy and Infrastructure

**Source paper:** Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0078 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0078 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A grid dispatcher plans hourly commitment, generation, and reserves for one independent operating day. Demand and reserve requirements must be met while respecting generating capacity, ramping limits, and minimum operating and shutdown durations. The same generation schedule must also satisfy transmission limits in normal operation and under every specified line contingency. The objective is to minimize startup, operating, and generation costs. Each operating day receives an independent initial state and operating plan.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Xavier, Álinson S.; Qiu, Feng; Ahmed, Shabbir. (2021). Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems. INFORMS Journal on Computing, 33(2), 739–756. [DOI: 10.1287/ijoc.2020.0976](https://doi.org/10.1287/ijoc.2020.0976)

```bibtex
@article{P0078,
  author = {Xavier, {\'{A}}linson S. and Qiu, Feng and Ahmed, Shabbir},
  title = {{Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2021},
  volume = {33},
  number = {2},
  pages = {739--756},
  doi = {10.1287/ijoc.2020.0976},
  url = {https://doi.org/10.1287/ijoc.2020.0976}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2020.0976) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2020.0976) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2020.0976)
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

Each of `large/I001` through `large/I003` schedules one 24-hour operating day. The model keeps 45 conventional generators and distributes the remaining original generator’s full nameplate capacity among 14,001, 14,002 or 14,003 physical generating devices at the same bus. Each device has its own identifier, rating, commitment, dispatch and reserve. All devices share hourly demand, reserve obligations and contingency transmission limits. Use `--devices` to set the fleet size and `--source-day` to select the source operating day.

---

<a name="chinese"></a>

# 电网调度中心的单日安全约束机组组合

[English](#english) · [简体中文](#chinese)

**P0078** · 能源与基础设施

**论文原名：** Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems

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

电网调度中心需要为一个独立运行日安排各机组逐小时的开停机、发电和备用。计划必须满足全部用电需求与备用要求，同时遵守机组容量、爬坡能力及最短连续开停机时间。正常运行和给定线路事故下的输电潮流都不能越限，且共用同一发电计划。目标是降低启动、开机和发电总费用；各个运行日分别确定自身的初始状态和运行计划。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Xavier, Álinson S.; Qiu, Feng; Ahmed, Shabbir. (2021). Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems. INFORMS Journal on Computing, 33(2), 739–756. [DOI: 10.1287/ijoc.2020.0976](https://doi.org/10.1287/ijoc.2020.0976)

```bibtex
@article{P0078,
  author = {Xavier, {\'{A}}linson S. and Qiu, Feng and Ahmed, Shabbir},
  title = {{Learning to Solve Large-Scale Security-Constrained Unit Commitment Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2021},
  volume = {33},
  number = {2},
  pages = {739--756},
  doi = {10.1287/ijoc.2020.0976},
  url = {https://doi.org/10.1287/ijoc.2020.0976}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2020.0976) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2020.0976) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2020.0976)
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

大实例 `large/I001` 至 `large/I003` 各调度一个连续的 24 小时运行日。模型保留原系统的 45 台常规机组，将另一台原机组的总额定容量分配给同一母线上的 14,001、14,002 或 14,003 台分布式发电设备。每台设备都有独立标识、额定容量、开停机、出力和备用决策。系统共同满足各小时的电力需求、备用要求与线路故障后的输电限制。运行生成器时，`--devices` 指定设备数量，`--source-day` 选择原始运行日。
