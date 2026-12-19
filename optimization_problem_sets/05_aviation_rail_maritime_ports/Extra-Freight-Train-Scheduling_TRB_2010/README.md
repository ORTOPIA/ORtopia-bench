<a name="english"></a>

# Scheduling Extra Freight Trains Around Fixed Passenger Services

[English](#english) · [简体中文](#chinese)

**P0416** · Aviation, Railways and Maritime Ports

**Source paper:** Scheduling extra freight trains on railway networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0416 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0416 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

Rail dispatchers insert additional freight trains around a fixed passenger timetable. They choose which freight requests to accept, which permitted routes to use, and departure and arrival times on each segment. Freight departures and intermediate stops may vary within allowed limits, with all movement completed within the day. Trains sharing track must satisfy same-direction headways and opposing-direction clearance requirements. The objective maximizes freight revenue after penalties for departure deviations, extra stopping time, and route detours.
<!-- benchmark:scenario-summary:end -->

The large cases offer competing freight requests for departure windows on a single two-segment corridor with fixed passenger service. Gurobi retains train-pair ordering, event times and dwell constraints. Verification checks both departure and arrival headways, including the passenger train. Each window admits at most one request, so its maximum profit contributes an independent bound on the timetable objective. The large solver requires NumPy, SciPy and gurobipy.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Cacchiani, Valentina; Caprara, Alberto; Toth, Paolo. (2010). Scheduling extra freight trains on railway networks. Transportation Research Part B: Methodological, 44(2), 215–231. [DOI: 10.1016/j.trb.2009.07.007](https://doi.org/10.1016/j.trb.2009.07.007)

```bibtex
@article{P0416,
  author = {Cacchiani, Valentina and Caprara, Alberto and Toth, Paolo},
  title = {{Scheduling extra freight trains on railway networks}},
  journal = {Transportation Research Part B: Methodological},
  year = {2010},
  volume = {44},
  number = {2},
  pages = {215--231},
  doi = {10.1016/j.trb.2009.07.007},
  url = {https://doi.org/10.1016/j.trb.2009.07.007}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2009.07.007) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2009.07.007)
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

# 在固定客运时刻周围安排加开货运列车

[English](#english) · [简体中文](#chinese)

**P0416** · 民航、铁路与海运港口

**论文原名：** Scheduling extra freight trains on railway networks

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0416 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

铁路调度人员在固定客运时刻表周围安排加开的货运列车，决定接纳哪些货运请求、采用哪条允许路线及各区间的出发到达时刻。货车可以在允许范围内调整首发时间和中间站停留，但所有运行须在日内时域完成。共用轨道上的同向列车要保持出发和到达安全间隔，反向列车须满足区间清空要求。目标是提高承运收益，并控制首发偏移、额外停站和路线绕行费用。
<!-- benchmark:scenario-summary:end -->

大实例让多个候选货运列车在同一日、同一双区段走廊上争取发车时段。Gurobi 求解时保留每对列车的区段先后顺序、时刻和停站约束。检查器复核固定客车和全部货车的出发、到达安全间隔。每个时段至多接受一个请求，各时段最高利润之和给出可复核的目标上界。大实例运行需要 NumPy、SciPy 和 gurobipy。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Cacchiani, Valentina; Caprara, Alberto; Toth, Paolo. (2010). Scheduling extra freight trains on railway networks. Transportation Research Part B: Methodological, 44(2), 215–231. [DOI: 10.1016/j.trb.2009.07.007](https://doi.org/10.1016/j.trb.2009.07.007)

```bibtex
@article{P0416,
  author = {Cacchiani, Valentina and Caprara, Alberto and Toth, Paolo},
  title = {{Scheduling extra freight trains on railway networks}},
  journal = {Transportation Research Part B: Methodological},
  year = {2010},
  volume = {44},
  number = {2},
  pages = {215--231},
  doi = {10.1016/j.trb.2009.07.007},
  url = {https://doi.org/10.1016/j.trb.2009.07.007}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2009.07.007) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2009.07.007)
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
