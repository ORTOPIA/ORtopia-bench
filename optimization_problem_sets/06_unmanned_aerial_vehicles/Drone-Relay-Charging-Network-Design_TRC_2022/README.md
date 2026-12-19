<a name="english"></a>

# Drone charging-relay network design

[English](#english) · [简体中文](#chinese)

**P0164** · Unmanned Aerial Vehicles

Energy and Infrastructure. Select intermediate charging stations from candidate locations to form a flight-reachable replenishment network.

**Source paper:** Point-to-point drone-based delivery network design with intermediate charging stations

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0164 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A drone operator designs a relay-charging network extending from existing hubs to cover every demand location. It selects candidate stations and connects the terminal stations serving demand to a hub through feasible flight links. Each link must meet flight-range and obstacle-clearance requirements, and demand must lie within a connected terminal’s service radius. Intermediate stations used by those connections must also be opened. The design balances connection length against the number of stations required.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Pinto, Roberto; Lagorio, Alexandra. (2022). Point-to-point drone-based delivery network design with intermediate charging stations. Transportation Research Part C: Emerging Technologies, 135, Article 103506. [DOI: 10.1016/j.trc.2021.103506](https://doi.org/10.1016/j.trc.2021.103506)

```bibtex
@article{P0164,
  author = {Pinto, Roberto and Lagorio, Alexandra},
  title = {{Point-to-point drone-based delivery network design with intermediate charging stations}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {135},
  pages = {103506},
  doi = {10.1016/j.trc.2021.103506},
  url = {https://doi.org/10.1016/j.trc.2021.103506}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trc.2021.103506) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trc.2021.103506)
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

The three large instances contain 709, 710 and 711 delivery zones. All routes start at a single hub and share a chain of relay stations. A route to a zone’s service terminal can enter the chain at earlier relay stations. The source generator determines the candidate stations, coverage of the local terminals, reachable arcs and distances. Use `--sparse-coverage --size` to set the zone count and record each station’s covered customers.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 无人机中继充电网络

[English](#english) · [简体中文](#chinese)

**P0164** · 无人机

能源与基础设施。从候选地点选择充电中继站，形成可航达的补能网络。

**论文原名：** Point-to-point drone-based delivery network design with intermediate charging stations

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0164 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

无人机运营商需要从既有枢纽向外建设中继充电网络，为所有需求地点提供覆盖。方案选择启用哪些候选充电站，并把承担末端覆盖的站点通过可飞行连接接到一个枢纽。每段航路必须满足续航及避障条件，需求地点也要处在末端站的服务半径内，实际经过的中继站必须启用。设计在连接距离与建站数量之间权衡，尽量降低整体网络建设评价。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Pinto, Roberto; Lagorio, Alexandra. (2022). Point-to-point drone-based delivery network design with intermediate charging stations. Transportation Research Part C: Emerging Technologies, 135, Article 103506. [DOI: 10.1016/j.trc.2021.103506](https://doi.org/10.1016/j.trc.2021.103506)

```bibtex
@article{P0164,
  author = {Pinto, Roberto and Lagorio, Alexandra},
  title = {{Point-to-point drone-based delivery network design with intermediate charging stations}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2022},
  volume = {135},
  pages = {103506},
  doi = {10.1016/j.trc.2021.103506},
  url = {https://doi.org/10.1016/j.trc.2021.103506}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2021.103506) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2021.103506)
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

三个大实例分别包含 709、710 和 711 个配送服务区。所有配送线路从同一个枢纽出发，共享按序连接的中继站。每个区域的终端线路可从多个较早中继站进入链路。候选站和两类本地终端的覆盖范围、可达弧与距离均按原生成器构造。`--sparse-coverage --size` 指定服务区数，输入只列出各站实际覆盖的客户。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
