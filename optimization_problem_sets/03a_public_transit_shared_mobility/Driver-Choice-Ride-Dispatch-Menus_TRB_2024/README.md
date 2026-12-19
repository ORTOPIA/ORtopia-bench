<a name="english"></a>

# Order Menus for Drivers Who May Decline

[English](#english) · [简体中文](#chinese)

**P0111** · Public Transit and Shared Mobility

**Source paper:** Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0111 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A mobility platform prepares an individual menu of unmatched orders for each idle driver during a dispatch window. Limits apply both to menu size and to how many drivers see each order. Drivers may choose one displayed order or decline altogether, with probabilities determined by order attractiveness and the appeal of declining. Multiple drivers choosing the same order count as only one successful match. The platform seeks to maximize the expected number of distinct orders matched.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yang, Yue; Umboh, Seeun William; Ramezani, Mohsen. (2024). Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization. Transportation Research Part B: Methodological, 190, Article 103082. [DOI: 10.1016/j.trb.2024.103082](https://doi.org/10.1016/j.trb.2024.103082)

```bibtex
@article{P0111,
  author = {Yang, Yue and Umboh, Seeun William and Ramezani, Mohsen},
  title = {{Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {190},
  pages = {103082},
  doi = {10.1016/j.trb.2024.103082},
  url = {https://doi.org/10.1016/j.trb.2024.103082}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.trb.2024.103082) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.trb.2024.103082)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large cases, plus [three cold-start inputs](data_instances/medium_large/README.md) with 10,000–200,000 binary variables |
| [empirical_data](empirical_data/meituan_peak/README.md) | Meituan · 250 couriers and 200 orders in one peak-time snapshot, 50,000 binary offers |
| [Gurobi · 3,600 s](../../../benchmarks/gurobi-3600s/README.md) | Cold-start traces and replay for 1, 8 and 16 threads |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


Run the [Gurobi baseline](gurobi_menus_baseline.py) on large I001 with a one-hour budget using `python gurobi_menus_baseline.py data_instances/large/I001/instance.json 3600 NEW_DIRECTORY`. The default and maximum budget is 3600 seconds. Earlier runs with an 1800-second budget are recorded separately as historical comparisons.

<!-- benchmark:standard-submission:start -->
Use the [large menu template](solution_template.large.json) for the medium_large and large multi-exposure markets and the [original template](solution_template.json) for earlier instances. In a copy, enter the SHA-256 of the chosen instance and fill in your decisions. Remove the top-level `template` marker before submission.
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 允许司机拒单的订单菜单安排

[English](#english) · [简体中文](#chinese)

**P0111** · 公交与共享出行运营

**论文原名：** Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization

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

出行平台需要在一个派单窗口内，为空闲司机分别展示一组待匹配订单。每位司机看到的订单数、每个订单被展示给多少司机都有上限，司机可以从菜单中选择一单，也可以拒单。订单吸引力与拒单倾向决定接受概率，多名司机选择同一订单时只计一次成功匹配。平台希望提高实际匹配到的不同订单数量的期望，兼顾不同司机的接受偏好与菜单展示资源。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yang, Yue; Umboh, Seeun William; Ramezani, Mohsen. (2024). Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization. Transportation Research Part B: Methodological, 190, Article 103082. [DOI: 10.1016/j.trb.2024.103082](https://doi.org/10.1016/j.trb.2024.103082)

```bibtex
@article{P0111,
  author = {Yang, Yue and Umboh, Seeun William and Ramezani, Mohsen},
  title = {{Freelance drivers with a decline choice: Dispatch menus in on-demand mobility services for assortment optimization}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {190},
  pages = {103082},
  doi = {10.1016/j.trb.2024.103082},
  url = {https://doi.org/10.1016/j.trb.2024.103082}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2024.103082) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2024.103082)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与可行性校验 |
| [data_instances](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例，另有 [3 个中大型冷启动输入](data_instances/medium_large/README.md)，含 1 万至 20 万个二元变量 |
| [empirical_data](empirical_data/meituan_peak/README.md) | 美团午高峰同轮 250 名骑手与 200 个订单，共 50,000 个二元决策 |
| [Gurobi · 3,600 s](../../../benchmarks/gurobi-3600s/README.md) | 1、8、16 线程冷启动轨迹与独立验解 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

`generator.py` 包含实例构造、求解、可行性校验代码及所需基础数据，可单独运行。运行 `python generator.py --help` 查看规模、随机种子及输出参数。请安装该题使用的第三方库，使用 Gurobi 的题目需配置许可证。


大实例 I001 的 [Gurobi 对照](gurobi_menus_baseline.py)采用一小时预算。可在题目录运行 `python gurobi_menus_baseline.py data_instances/large/I001/instance.json 3600 NEW_DIRECTORY`。默认和最高预算均为 3600 秒。先前的 1800 秒运行单列为历史对照。

<!-- benchmark:standard-submission:start -->
多司机曝光的中大型和大型实例使用[大实例菜单模板](solution_template.large.json)，其他实例使用[原模板](solution_template.json)。填写所选实例文件的 SHA-256 和决策，删除顶层 `template` 标记后提交。
<!-- benchmark:standard-submission:end -->
