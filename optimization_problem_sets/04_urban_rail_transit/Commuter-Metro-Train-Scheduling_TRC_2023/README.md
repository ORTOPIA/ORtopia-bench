<a name="english"></a>

# Train timetables and speed profiles for commuter and metro services

[English](#english) · [简体中文](#chinese)

**P0154** · Urban Rail Transit

**Source paper:** Train schedule optimization for commuter-metro networks

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0154 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0154 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0154 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0154 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The original bidirectional ten-station corridor runs 27,800, 27,802 or 27,804 successive services per direction. Each actual train can change both its acceleration and braking switch times on each section. The original constructive method selects safe headways and three-phase speed trajectories. Integer phase times, motion and distance equations, ordering and fixed/moving block safety are checked. Common section running times allow an exact search for the most restrictive overlapping train for each follower. Submissions accept ordinary numeric arrays and shape-tagged compressed little-endian float64 arrays.

A rail operator coordinates ordinary and through trains on commuter-rail and metro services that share parts of their infrastructure. It chooses departure sequencing, timing, and speed profiles while respecting prescribed section running times, speed limits, and acceleration and braking capabilities. Shared sections require safe separation, with additional braking-based checks where operations overlap under the relevant signaling conditions. The objective is to minimize the sum of the times at which all trains reach their destinations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chai, Simin; Yin, Jiateng; D’Ariano, Andrea; Samà, Marcella; Tang, Tao. (2023). Train schedule optimization for commuter-metro networks. Transportation Research Part C: Emerging Technologies, 155, Article 104278. [DOI: 10.1016/j.trc.2023.104278](https://doi.org/10.1016/j.trc.2023.104278)

```bibtex
@article{P0154,
  author = {Chai, Simin and Yin, Jiateng and D'Ariano, Andrea and Sam{\`{a}}, Marcella and Tang, Tao},
  title = {{Train schedule optimization for commuter-metro networks}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104278},
  doi = {10.1016/j.trc.2023.104278},
  url = {https://doi.org/10.1016/j.trc.2023.104278}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2023.104278) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2023.104278)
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

# 市郊铁路与地铁的列车时刻和速度安排

[English](#english) · [简体中文](#chinese)

**P0154** · 城市轨道交通

**论文原名：** Train schedule optimization for commuter-metro networks

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0154 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0154 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

三个大实例在原有双向十站通勤线上连续安排每方向 27,800、27,802、27,804 个班次。每个列车运行区间都可以单独改变牵引和制动切换时刻。原构造算法给出安全发车间隔和三段速度曲线。检查器验证整数切换时刻、速度与距离等式、列车先后和固定或移动闭塞；固定区间运行时间使每个跟随列车只需检查对其最严格的重叠列车。提交可使用普通数组或带形状的小端 float64 压缩数组。

铁路运营方需要在部分共线的市郊铁路与地铁网络中，协调普通车和直通车的发车顺序、运行时刻与速度变化。列车要满足给定区段运行时间、速度和加减速能力，并在共享资源上保持安全间隔。不同闭塞条件下还要考虑制动能力和运行重叠时的安全要求。运营方希望在这些条件下，让所有列车到达各自终点的时间总和尽可能小。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chai, Simin; Yin, Jiateng; D’Ariano, Andrea; Samà, Marcella; Tang, Tao. (2023). Train schedule optimization for commuter-metro networks. Transportation Research Part C: Emerging Technologies, 155, Article 104278. [DOI: 10.1016/j.trc.2023.104278](https://doi.org/10.1016/j.trc.2023.104278)

```bibtex
@article{P0154,
  author = {Chai, Simin and Yin, Jiateng and D'Ariano, Andrea and Sam{\`{a}}, Marcella and Tang, Tao},
  title = {{Train schedule optimization for commuter-metro networks}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104278},
  doi = {10.1016/j.trc.2023.104278},
  url = {https://doi.org/10.1016/j.trc.2023.104278}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104278) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104278)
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
