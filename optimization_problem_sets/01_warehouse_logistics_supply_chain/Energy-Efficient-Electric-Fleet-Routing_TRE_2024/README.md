<a name="english"></a>

# Energy-Conserving Routes and Charging for Different Electric Vehicles

[English](#english) · [简体中文](#chinese)

**P0160** · Warehousing, Logistics and Supply Chains

Energy and Infrastructure. Coordinate vehicle or flight service plans with replenishment plans, choosing charging times, durations, or energy quantities.

**Source paper:** Saving energy with eco-friendly routing of an electric vehicle fleet

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0160 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0160 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electric-fleet operator routes vehicles to serve every customer and decides whether to charge at customer locations or intermediate stations. Vehicles differ in payload, battery, and charging capabilities, while travel times and expected energy consumption depend on the time period. Each vehicle must return to the depot on time and maintain acceptable battery levels, allowing for charging duration and later depot replenishment. The operator coordinates routes and charging quantities to minimize total driving energy consumption.
<!-- benchmark:scenario-summary:end -->


A shared fleet of 800, 801 or 802 EVs serves two customers and one charging stop per delivery region. Vehicles can exchange regions with the same payload, and both visit orders meet battery and return-time limits. Counting only road arcs the vehicles can actually traverse gives 1,250,032, 1,167,544 and 1,175,344 selectable decisions. Gurobi solves the fleet-wide assignment of vehicles, regions and tour orientations. The checker then verifies travel, connectivity, payload, battery levels, charging requirements and time against the original model.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Woo, Soomin; Choi, Eric Yongkeun; Moura, Scott J.; Borrelli, Francesco. (2024). Saving energy with eco-friendly routing of an electric vehicle fleet. Transportation Research Part E: Logistics and Transportation Review, 189, Article 103644. [DOI: 10.1016/j.tre.2024.103644](https://doi.org/10.1016/j.tre.2024.103644)

```bibtex
@article{P0160,
  author = {Woo, Soomin and Choi, Eric Yongkeun and Moura, Scott J. and Borrelli, Francesco},
  title = {{Saving energy with eco-friendly routing of an electric vehicle fleet}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {189},
  pages = {103644},
  doi = {10.1016/j.tre.2024.103644},
  url = {https://doi.org/10.1016/j.tre.2024.103644}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2024.103644) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2024.103644)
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

# 异质电动车队的节能路径及充电安排

[English](#english) · [简体中文](#chinese)

**P0160** · 仓储、物流、供应链

能源与基础设施。联合选择车辆或飞行服务计划与补能计划，决定充电时机、时长或电量。

**论文原名：** Saving energy with eco-friendly routing of an electric vehicle fleet

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0160 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0160 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电动车队运营者需要为全部客户安排配送路线，并选择是否在客户点或途中充电站补电。不同车辆有各自的载重、电池和充电能力，行驶时间与预计能耗还会随时段变化。每辆车必须按时返回仓库，沿途电量保持安全范围，充电也要兼顾停留时间和回仓后的补电条件。运营者希望协调访问顺序、充电位置与充电量，使全车队行驶能耗尽可能低。
<!-- benchmark:scenario-summary:end -->


三个大实例在同一车队内分别安排 800、801、802 辆电动车，每个配送区有两位客户和一个充电站点。同载重车辆可互换配送区，两种访问顺序都能在电池容量内驶完全程并按时返回。仅计车辆实际可选的道路弧，三例分别有 1,250,032、1,167,544、1,175,344 个决策变量。Gurobi 在整个车队上求解车辆、区域及行驶方向的分配，随后逐条核算原模型的行程、连接流、载重、电量、充电需求和时间。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Woo, Soomin; Choi, Eric Yongkeun; Moura, Scott J.; Borrelli, Francesco. (2024). Saving energy with eco-friendly routing of an electric vehicle fleet. Transportation Research Part E: Logistics and Transportation Review, 189, Article 103644. [DOI: 10.1016/j.tre.2024.103644](https://doi.org/10.1016/j.tre.2024.103644)

```bibtex
@article{P0160,
  author = {Woo, Soomin and Choi, Eric Yongkeun and Moura, Scott J. and Borrelli, Francesco},
  title = {{Saving energy with eco-friendly routing of an electric vehicle fleet}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {189},
  pages = {103644},
  doi = {10.1016/j.tre.2024.103644},
  url = {https://doi.org/10.1016/j.tre.2024.103644}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103644) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103644)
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
