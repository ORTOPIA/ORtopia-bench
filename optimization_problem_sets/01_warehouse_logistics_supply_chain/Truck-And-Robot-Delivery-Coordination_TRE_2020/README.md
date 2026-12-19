<a name="english"></a>

# Truck and Delivery Robot Rendezvous Planning

[English](#english) · [简体中文](#chinese)

**P0177** · Warehousing, Logistics and Supply Chains

**Source paper:** Optimization and analysis of a robot-assisted last mile delivery system

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0177 mathematical model, page 1 of 1](assets/mathematical_model_en/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A delivery operator uses one truck and one delivery robot, departing together from a depot and returning together. The tour consists of coordinated operations in which they separate to serve customers and then meet again; the robot has limited parcel capacity and can ride on the truck when not deployed. Each operation lasts until the slower participant finishes, including customer service and robot handling. The operator seeks a connected plan covering all customers with the shortest total delivery time.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Simoni, Michele D.; Kutanoglu, Erhan; Claudel, Christian G. (2020). Optimization and analysis of a robot-assisted last mile delivery system. Transportation Research Part E: Logistics and Transportation Review, 142, Article 102049. [DOI: 10.1016/j.tre.2020.102049](https://doi.org/10.1016/j.tre.2020.102049)

```bibtex
@article{P0177,
  author = {Simoni, Michele D. and Kutanoglu, Erhan and Claudel, Christian G.},
  title = {{Optimization and analysis of a robot-assisted last mile delivery system}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2020},
  volume = {142},
  pages = {102049},
  doi = {10.1016/j.tre.2020.102049},
  url = {https://doi.org/10.1016/j.tre.2020.102049}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2020.102049) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2020.102049)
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

# 卡车与配送机器人的共同出发和会合安排

[English](#english) · [简体中文](#chinese)

**P0177** · 仓储、物流、供应链

**论文原名：** Optimization and analysis of a robot-assisted last mile delivery system

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0177 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送运营者使用一辆卡车和一台配送机器人，从仓库共同出发并最终一同返回。行程由多次共同出发、分别配送和重新会合的操作组成，机器人每次携带的包裹数量有限，不出任务时可以随车行驶。每次操作需要等待较慢的一方完成，还要计入客户服务以及机器人的装卸时间。目标是在覆盖全部客户并保持行程连通的前提下，缩短总配送时间。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Simoni, Michele D.; Kutanoglu, Erhan; Claudel, Christian G. (2020). Optimization and analysis of a robot-assisted last mile delivery system. Transportation Research Part E: Logistics and Transportation Review, 142, Article 102049. [DOI: 10.1016/j.tre.2020.102049](https://doi.org/10.1016/j.tre.2020.102049)

```bibtex
@article{P0177,
  author = {Simoni, Michele D. and Kutanoglu, Erhan and Claudel, Christian G.},
  title = {{Optimization and analysis of a robot-assisted last mile delivery system}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2020},
  volume = {142},
  pages = {102049},
  doi = {10.1016/j.tre.2020.102049},
  url = {https://doi.org/10.1016/j.tre.2020.102049}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2020.102049) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2020.102049)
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
