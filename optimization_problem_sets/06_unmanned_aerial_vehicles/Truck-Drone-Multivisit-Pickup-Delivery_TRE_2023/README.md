<a name="english"></a>

# Coordinating Trucks and Drones for Pickup and Delivery

[English](#english) · [简体中文](#chinese)

**P0041** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** The multi-visit drone routing problem for pickup and delivery services

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0041 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0041 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator coordinates trucks and their drones to collect and deliver customer goods. It assigns customers to truck or drone service and plans multi-stop flights, rendezvous, and battery changes. Each customer is served once, and some are eligible only for truck service. Both vehicles have load limits, while drone energy use depends on payload, flight distance, service time, and hovering. The operator synchronizes routes and timing to meet capacity and battery requirements while minimizing truck mileage costs, drone energy costs, and the cost of deploying truck-drone combinations.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Meng, Shanshan; Guo, Xiuping; Li, Dong; Liu, Guoquan. (2023). The multi-visit drone routing problem for pickup and delivery services. Transportation Research Part E: Logistics and Transportation Review, 169, Article 102990. [DOI: 10.1016/j.tre.2022.102990](https://doi.org/10.1016/j.tre.2022.102990)

```bibtex
@article{P0041,
  author = {Meng, Shanshan and Guo, Xiuping and Li, Dong and Liu, Guoquan},
  title = {{The multi-visit drone routing problem for pickup and delivery services}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {169},
  pages = {102990},
  doi = {10.1016/j.tre.2022.102990},
  url = {https://doi.org/10.1016/j.tre.2022.102990}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2022.102990) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2022.102990)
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

# 卡车与无人机协同多点取送货安排

[English](#english) · [简体中文](#chinese)

**P0041** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** The multi-visit drone routing problem for pickup and delivery services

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

配送运营方要协调卡车与随车无人机完成客户的取送货，决定哪些客户由卡车服务、哪些由无人机连续飞往多个地点服务，并安排发射、会合和换电。每位客户只能得到一次服务，部分客户只能由卡车访问。卡车和无人机都有载重限制，无人机能耗还随负载、飞行距离、服务与悬停时间变化。运营方需要同步两者的路线和时刻，在续航与交接要求下减少卡车里程、无人机能耗和组合车辆使用费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Meng, Shanshan; Guo, Xiuping; Li, Dong; Liu, Guoquan. (2023). The multi-visit drone routing problem for pickup and delivery services. Transportation Research Part E: Logistics and Transportation Review, 169, Article 102990. [DOI: 10.1016/j.tre.2022.102990](https://doi.org/10.1016/j.tre.2022.102990)

```bibtex
@article{P0041,
  author = {Meng, Shanshan and Guo, Xiuping and Li, Dong and Liu, Guoquan},
  title = {{The multi-visit drone routing problem for pickup and delivery services}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {169},
  pages = {102990},
  doi = {10.1016/j.tre.2022.102990},
  url = {https://doi.org/10.1016/j.tre.2022.102990}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2022.102990) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2022.102990)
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
