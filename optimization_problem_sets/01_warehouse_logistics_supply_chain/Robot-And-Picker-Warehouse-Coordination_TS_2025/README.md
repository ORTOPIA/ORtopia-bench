<a name="english"></a>

# Coordinated Warehouse Picking by Robots and Pickers

[English](#english) · [简体中文](#chinese)

**P0174** · Warehousing, Logistics and Supply Chains

**Source paper:** Optimizing Warehouse Operations with Autonomous Mobile Robots

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0174 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0174 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0174 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A warehouse assigns orders to mobile robots and sends human pickers to meet them at storage shelves. Planning jointly determines picking quantities, robot and picker routes, and the order in which robots receive service at each shelf. Stock availability, robot weight and volume capacities, and order limits must be respected. Robots may need to wait for a picker and for earlier shelf service to finish. The warehouse aims to bring the last robot to its route endpoint as early as possible.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Zhen, Lu; Tan, Zheyi; de Koster, René; He, Xueting; Wang, Shuaian; Wang, Huiwen. (2025). Optimizing Warehouse Operations with Autonomous Mobile Robots. Transportation Science, 59(5), 1130–1152. [DOI: 10.1287/trsc.2024.0800](https://doi.org/10.1287/trsc.2024.0800)

```bibtex
@article{P0174,
  author = {Zhen, Lu and Tan, Zheyi and de Koster, Ren{\'{e}} and He, Xueting and Wang, Shuaian and Wang, Huiwen},
  title = {{Optimizing Warehouse Operations with Autonomous Mobile Robots}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {5},
  pages = {1130--1152},
  doi = {10.1287/trsc.2024.0800},
  url = {https://doi.org/10.1287/trsc.2024.0800}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/trsc.2024.0800) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/trsc.2024.0800)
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

## Decisions and verification for large instances

Two robots and one picker jointly serve all racks, with two orders per rack. Assigning one order to each robot lets all three resources follow any common rack permutation, waiting while the picker handles the two robots in sequence at each stop. With n racks at least 3n(n−1) original directed resource-specific rack-to-rack route choices can change. The reference `warehouse_plan` retains the route, order, synchronization and stock coordinates.

---

<a name="chinese"></a>

# 机器人与拣货员协同完成仓库订单

[English](#english) · [简体中文](#chinese)

**P0174** · 仓储、物流、供应链

**论文原名：** Optimizing Warehouse Operations with Autonomous Mobile Robots

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0174 数学模型，第 1 页，共 4 页](assets/mathematical_model/page-01.svg)

![P0174 数学模型，第 2 页，共 4 页](assets/mathematical_model/page-02.svg)

![P0174 数学模型，第 3 页，共 4 页](assets/mathematical_model/page-03.svg)

![P0174 数学模型，第 4 页，共 4 页](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

仓库需要把订单分配给移动机器人，并安排拣货员到货架与机器人协同取货。方案要同时决定各货架取货数量、机器人和拣货员的访问路线以及货架服务顺序。商品库存、机器人重量体积容量和可接订单数都有限，同一货架的机器人还需排队等待拣货员。仓库希望减少资源之间的等待，让最晚完成路线的机器人尽早到达终点。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhen, Lu; Tan, Zheyi; de Koster, René; He, Xueting; Wang, Shuaian; Wang, Huiwen. (2025). Optimizing Warehouse Operations with Autonomous Mobile Robots. Transportation Science, 59(5), 1130–1152. [DOI: 10.1287/trsc.2024.0800](https://doi.org/10.1287/trsc.2024.0800)

```bibtex
@article{P0174,
  author = {Zhen, Lu and Tan, Zheyi and de Koster, Ren{\'{e}} and He, Xueting and Wang, Shuaian and Wang, Huiwen},
  title = {{Optimizing Warehouse Operations with Autonomous Mobile Robots}},
  journal = {Transportation Science},
  year = {2025},
  volume = {59},
  number = {5},
  pages = {1130--1152},
  doi = {10.1287/trsc.2024.0800},
  url = {https://doi.org/10.1287/trsc.2024.0800}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/trsc.2024.0800) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/trsc.2024.0800)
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

## 大实例的决策与验解

两个机器人与一位拣货员共同服务所有货架。每个货架有两笔真实订单。将两单分别分给两台机器人后，三位作业者可以按任意相同的货架排列作业，并在每一站等待拣货员依次完成两次处理。因此有 n 个货架时，原模型中至少 3n(n−1) 个带方向的作业者货架间路径选择可变。参考解保留 `warehouse_plan` 的完整行程、订单、同步和库存坐标。
