<a name="english"></a>

# Full-length and short-turn train service planning

[English](#english) · [简体中文](#chinese)

**P0158** · Urban Rail Transit

**Source paper:** Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0158 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0158 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A rail operator schedules full-length and short-turn services in both directions, choosing departure times, service types, and rolling-stock connections. Demand varies by scenario: some passengers wait for a full-length train, while others accept a short-turn journey followed by a transfer, influenced by crowding. Queued and transferring passengers retain their destinations, and train capacity and rolling stock are limited. A common timetable balances undesirable loading levels, passenger backlogs, and the number of trainsets required.
<!-- benchmark:scenario-summary:end -->


The 80, 81 and 82 peak-demand realizations share a 26-station corridor, 48 services and one fleet. On a feasible through-service timetable, 1,236,320, 1,251,774 and 1,267,228 OD/class boarding quantities have room to exchange passengers with another destination at the same service and stop. The solver searches common departures and short turns, matches rolling stock, and assigns onboard capacity under each realization. Submitted allocations can override all three destination-class vectors at any event. Replay checks demand, transfers, compulsory boarding at available capacity and corridor-wide conservation.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Fangsheng; Wang, Pengling; Zhu, Zixuan; Xu, Ruihua; Pan, Hanchuan; Bešinović, Nikola. (2024). Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior. Transportation Research Part C: Emerging Technologies, 169, Article 104855. [DOI: 10.1016/j.trc.2024.104855](https://doi.org/10.1016/j.trc.2024.104855)

```bibtex
@article{P0158,
  author = {Wang, Fangsheng and Wang, Pengling and Zhu, Zixuan and Xu, Ruihua and Pan, Hanchuan and Be{\v{s}}inovi{\'{c}}, Nikola},
  title = {{Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {169},
  pages = {104855},
  doi = {10.1016/j.trc.2024.104855},
  url = {https://doi.org/10.1016/j.trc.2024.104855}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2024.104855) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2024.104855)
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

# 全程与短线列车协同运营

[English](#english) · [简体中文](#chinese)

**P0158** · 城市轨道交通

**论文原名：** Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0158 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0158 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

铁路运营商需要协同安排两个方向的全长与短交路列车，确定发车时间、服务类型和车底接续。乘客需求存在不同情景，有人等待全长列车，有人愿意先乘短交路再换乘；这些选择也受拥挤程度影响。未上车和需换乘的乘客持续保留目的地信息，车辆容量与可用车底有限。目标是在统一时刻表下，兼顾拥挤或低载客率、乘客积压以及车底使用量。
<!-- benchmark:scenario-summary:end -->


80、81、82 种高峰客流情景共用一条 26 站线路、48 个服务班次及同一车队。在一个满足车底约束的全程运行图下，只统计同一班次和车站确有余量与另一目的地交换名额的登乘量，三个实例分别有 1,236,320、1,251,774 和 1,267,228 个可调 OD／乘客类别变量。求解器仍联动搜索共同发车时刻与大小交路、匹配车底、按情景分配车内名额。可以逐事件提交任意三类目的地分配，检查器重算需求、换乘、容量饱和与全程守恒。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Fangsheng; Wang, Pengling; Zhu, Zixuan; Xu, Ruihua; Pan, Hanchuan; Bešinović, Nikola. (2024). Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior. Transportation Research Part C: Emerging Technologies, 169, Article 104855. [DOI: 10.1016/j.trc.2024.104855](https://doi.org/10.1016/j.trc.2024.104855)

```bibtex
@article{P0158,
  author = {Wang, Fangsheng and Wang, Pengling and Zhu, Zixuan and Xu, Ruihua and Pan, Hanchuan and Be{\v{s}}inovi{\'{c}}, Nikola},
  title = {{Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {169},
  pages = {104855},
  doi = {10.1016/j.trc.2024.104855},
  url = {https://doi.org/10.1016/j.trc.2024.104855}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104855) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104855)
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
