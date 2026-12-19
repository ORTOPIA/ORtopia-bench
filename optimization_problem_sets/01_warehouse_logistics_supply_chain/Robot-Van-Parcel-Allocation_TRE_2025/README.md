<a name="english"></a>

# Allocating Parcel Deliveries to Trucks and Local Robots

[English](#english) · [简体中文](#chinese)

**P0347** · Warehousing, Logistics and Supply Chains

**Source paper:** Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0347 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator assigns parcels either to direct truck delivery or to robots serving their designated areas, while choosing how many robots and trucks to activate. Oversized or overweight parcels require trucks. Robots cannot work outside their areas and must respect parcel-count limits and maximum separation between jointly assigned parcels. Trucks support both direct deliveries and robot replenishment. The objective minimizes delivery, equipment activation, and replenishment costs. The allocation jointly determines delivery modes and equipment requirements for the given distribution of parcels.
<!-- benchmark:scenario-summary:end -->

For large cases, parcel-to-parcel distances are absolute differences of the positions in `package_positions`. The sparse Gurobi model keeps every permitted parcel–robot assignment and the two zones share truck capacity. Each robot carries at most two parcels. Matching compatible parcels in position order provides an independent cost bound. Results report both the native Gurobi status and the optimality certificate. Install NumPy, SciPy and gurobipy to solve the large cases.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Klar, Robert; Arvidsson, Niklas; Rudmark, Daniel. (2025). Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation. Transportation Research Part E: Logistics and Transportation Review, 204, Article 104392. [DOI: 10.1016/j.tre.2025.104392](https://doi.org/10.1016/j.tre.2025.104392)

```bibtex
@article{P0347,
  author = {Klar, Robert and Arvidsson, Niklas and Rudmark, Daniel},
  title = {{Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {204},
  pages = {104392},
  doi = {10.1016/j.tre.2025.104392},
  url = {https://doi.org/10.1016/j.tre.2025.104392}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2025.104392) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2025.104392)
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

# 将包裹配送分给卡车与区域机器人

[English](#english) · [简体中文](#chinese)

**P0347** · 仓储、物流、供应链

**论文原名：** Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0347 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送运营者将包裹分给卡车直送或所属区域内的机器人，并决定启用多少机器人及卡车。超出给定重量或尺寸门槛的大件必须由卡车送达，机器人不能跨区承接，且受件数容量及共同服务包裹之间的距离限制。卡车既承担直送工作，也为启用机器人提供补给支持。运营者需要结合各区包裹分布和设备能力，共同确定配送方式与设备投入，使包裹配送、设备启用和机器人补给的总费用最低。
<!-- benchmark:scenario-summary:end -->

大实例用一维位置表示包裹间距离，两个包裹的距离等于位置差的绝对值。稀疏 Gurobi 模型保留每个包裹对所属区域内每台机器人的分配选择。两个区域共用卡车容量。每台机器人最多配送两件包裹，按位置排序可给出本实例族可用配对数的上界。结果同时记录 Gurobi 原生状态与独立的成本最优性证明。求解大实例需要 NumPy、SciPy 和 gurobipy。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Klar, Robert; Arvidsson, Niklas; Rudmark, Daniel. (2025). Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation. Transportation Research Part E: Logistics and Transportation Review, 204, Article 104392. [DOI: 10.1016/j.tre.2025.104392](https://doi.org/10.1016/j.tre.2025.104392)

```bibtex
@article{P0347,
  author = {Klar, Robert and Arvidsson, Niklas and Rudmark, Daniel},
  title = {{Towards a new last-mile delivery system: Cost and energy-optimized robot and van allocation}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {204},
  pages = {104392},
  doi = {10.1016/j.tre.2025.104392},
  url = {https://doi.org/10.1016/j.tre.2025.104392}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2025.104392) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2025.104392)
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
