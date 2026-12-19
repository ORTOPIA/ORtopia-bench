# 按乘客服务偏好安排首公里拼车

[English](README.md) · **简体中文**

**P0081** · 公交与共享出行运营

**论文原名：** A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences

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

拼车平台需要安排不同车型把所有乘客从各接客点送往同一车站，决定启用车辆、乘客分组、接送顺序和时间。每位乘客只能由一辆车承接，车辆不能超员，并须满足准备时间、最早接客时间和最晚到站要求。乘客还对同乘人数与乘车时长有偏好，超出偏好会产生费用，高优先乘客的惩罚更高。平台希望兼顾行驶、用车成本与服务体验。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

He, Ping; Jin, Jian Gang; Trépanier, Martin; Schulte, Frederik. (2024). A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences. Transportation Research Part E: Logistics and Transportation Review, 192, Article 103749. [DOI: 10.1016/j.tre.2024.103749](https://doi.org/10.1016/j.tre.2024.103749)

```bibtex
@article{P0081,
  author = {He, Ping and Jin, Jian Gang and Tr{\'{e}}panier, Martin and Schulte, Frederik},
  title = {{A math-heuristic and exact algorithm for first-mile ridesharing problem with passenger service quality preferences}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2024},
  volume = {192},
  pages = {103749},
  doi = {10.1016/j.tre.2024.103749},
  url = {https://doi.org/10.1016/j.tre.2024.103749}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2024.103749) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2024.103749)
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

所有接驳车在同一停车场出发，搭载一位单人乘客和一个双人家庭前往同一车站。每辆三座车都可以服务任意单人与任意家庭，并可交换接人顺序。给定 K 辆车与各 K 组单人和家庭，原模型至少有 2K³ 个实际可选的、有方向的车辆接驳弧。完整方案沿用 `feeder_schedule`，验解器检查车辆容量、接人时间窗、到站时间与拼车成本。
