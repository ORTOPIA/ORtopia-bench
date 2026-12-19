<a name="english"></a>

# Charging and Generating Schedules for an Energy Store

[English](#english) · [简体中文](#chinese)

**P0062** · Energy and Infrastructure

**Source paper:** Optimization Formulations for Storage Devices with Disjoint Operating Modes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0062 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A storage operator uses time-dependent charging costs and generation revenues to decide when the device should charge, generate, or remain idle. Charging and generation cannot occur simultaneously, and power levels, energy conversion, and stored energy must stay within their operating limits. The initial energy level can be selected within its allowed range, and any specified final energy target must also be met. The operator coordinates the schedule to increase generation revenue after charging costs.
<!-- benchmark:scenario-summary:end -->


A single reservoir is scheduled for 500,010, 500,011 and 500,012 consecutive periods. Two complete feasible trajectories switch each interior period between charging and generation, establishing at least 1,000,016, 1,000,018 and 1,000,020 adjustable power decisions. The cases have zero minimum powers, and one period can span the full storage range. For any fixed sequence of modes, the continuous inventory levels satisfy order and endpoint constraints. A linear objective attains its optimum on levels drawn from the bounds, initial level and prescribed terminal level. A full-horizon dynamic program determines the shared boundaries. Gurobi verifies the original section MILPs, and the checker replays reservoir balance and revenue on the joined trajectory.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Baldick, Ross; Chen, Yonghong; Huang, Bing. (2023). Optimization Formulations for Storage Devices with Disjoint Operating Modes. Operations Research, 71(6), 1978–1996. [DOI: 10.1287/opre.2023.2482](https://doi.org/10.1287/opre.2023.2482)

```bibtex
@article{P0062,
  author = {Baldick, Ross and Chen, Yonghong and Huang, Bing},
  title = {{Optimization Formulations for Storage Devices with Disjoint Operating Modes}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1978--1996},
  doi = {10.1287/opre.2023.2482},
  url = {https://doi.org/10.1287/opre.2023.2482}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2023.2482) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2023.2482)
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

# 储能设备的充电与发电时段安排

[English](#english) · [简体中文](#chinese)

**P0062** · 能源与基础设施

**论文原名：** Optimization Formulations for Storage Devices with Disjoint Operating Modes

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

储能运营者根据各时段的充电费用和发电收入，安排设备何时充电、何时发电以及何时闲置。充电与发电不能同时进行，启用后的功率、能量转换和设备储能水平都受到规定范围限制。初始储能可在允许范围内选择；如果另有期末储能目标，也必须同时满足。运营者希望通过协调各时段的运行，提高发电收入扣除充电费用后的利润。
<!-- benchmark:scenario-summary:end -->


同一座水库连续调度 500,010、500,011、500,012 期。两条完整可行轨迹分别在每个内部时段选择充电和发电，因此三例至少有 1,000,016、1,000,018、1,000,020 个可变功率决策。三例的充放电最小值为零，单期最大功率足以跨越完整水位区间。固定每期充放方向后，相邻水位只剩次序和端点限制，线性目标在由上下界、初始水位和指定末水位组成的水平集合上能取到最优值。全时域动态规划确定端点，Gurobi 逐段核对原模型，再将各段连接并复算全部水量平衡与收益。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Baldick, Ross; Chen, Yonghong; Huang, Bing. (2023). Optimization Formulations for Storage Devices with Disjoint Operating Modes. Operations Research, 71(6), 1978–1996. [DOI: 10.1287/opre.2023.2482](https://doi.org/10.1287/opre.2023.2482)

```bibtex
@article{P0062,
  author = {Baldick, Ross and Chen, Yonghong and Huang, Bing},
  title = {{Optimization Formulations for Storage Devices with Disjoint Operating Modes}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1978--1996},
  doi = {10.1287/opre.2023.2482},
  url = {https://doi.org/10.1287/opre.2023.2482}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2023.2482) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2023.2482)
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
