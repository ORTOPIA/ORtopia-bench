<a name="english"></a>

# Collaborative Deliveries with One Drone per Truck under Fixed Demand

[English](#english) · [简体中文](#chinese)

**P0145** · Unmanned Aerial Vehicles

Warehousing, Logistics and Supply Chains. Coordinate truck delivery routes or stops with the customers and flight tasks assigned to drones.

**Source paper:** Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0145 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0145 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator serves currently known customers using trucks that each carry one drone. Decisions assign deliveries to trucks or drones and determine truck routes and drone launch and recovery points. Flights must respect payload, endurance, and customer eligibility, and a drone cannot undertake overlapping missions. Truck carrying capacity also limits assignments. Late deliveries and unserved customers incur penalties, so the operator balances truck travel, drone flight, lateness, and rejection costs.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Peng, Wenhao; Wang, Dujuan; Yin, Yunqiang; Cheng, T.C.E. (2025). Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response. Transportation Research Part E: Logistics and Transportation Review, 195, Article 103974. [DOI: 10.1016/j.tre.2025.103974](https://doi.org/10.1016/j.tre.2025.103974)

```bibtex
@article{P0145,
  author = {Peng, Wenhao and Wang, Dujuan and Yin, Yunqiang and Cheng, T.C.E.},
  title = {{Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {195},
  pages = {103974},
  doi = {10.1016/j.tre.2025.103974},
  url = {https://doi.org/10.1016/j.tre.2025.103974}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.103974) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.103974)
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

# 固定需求下卡车搭载单架无人机的协同配送

[English](#english) · [简体中文](#chinese)

**P0145** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0145 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送运营者需要用每辆搭载一架无人机的卡车，服务当前已经知道的客户。方案决定客户由卡车还是无人机配送、车辆路线及无人机发射和回收位置。飞行必须满足载重、续航和可空运要求，同一架无人机不能同时执行重叠任务，卡车总承运量也有限。客户可以延期或放弃服务，但分别承担迟到与拒单费用；目标是综合降低行驶、飞行及服务损失成本。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Peng, Wenhao; Wang, Dujuan; Yin, Yunqiang; Cheng, T.C.E. (2025). Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response. Transportation Research Part E: Logistics and Transportation Review, 195, Article 103974. [DOI: 10.1016/j.tre.2025.103974](https://doi.org/10.1016/j.tre.2025.103974)

```bibtex
@article{P0145,
  author = {Peng, Wenhao and Wang, Dujuan and Yin, Yunqiang and Cheng, T.C.E.},
  title = {{Multi-agent deep reinforcement learning-based truck-drone collaborative routing with dynamic emergency response}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {195},
  pages = {103974},
  doi = {10.1016/j.tre.2025.103974},
  url = {https://doi.org/10.1016/j.tre.2025.103974}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2025.103974) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2025.103974)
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
