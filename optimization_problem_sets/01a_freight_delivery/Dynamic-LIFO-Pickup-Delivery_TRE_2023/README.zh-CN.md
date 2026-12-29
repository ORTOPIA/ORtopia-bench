# 按后进先出装载安排已释放货物的动态取送

[English](README.md) · **简体中文**

**P0278** · 货运与配送调度

**论文原名：** A hierarchical optimization approach for dynamic pickup and delivery problem with LIFO constraints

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

运输调度人员随着订单释放，为车辆安排工厂访问、货物批次取送和装卸口使用。每批货物必须由同一辆车先取后送，装载后遵循后进先出原则，且不超过车辆容量。安排只能利用当前已知订单及已承诺状态，还须满足车辆可用时间、行驶和装卸耗时、有限装卸口互斥。大订单按给定批次完成，订单完工取最后一批交付时刻。目标是减少母订单迟到费用和全车队平均行驶里程。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Du, Jianhui; Zhang, Zhiqin; Wang, Xu; Lau, Hoong Chuin. (2023). A hierarchical optimization approach for dynamic pickup and delivery problem with LIFO constraints. Transportation Research Part E: Logistics and Transportation Review, 175, Article 103131. [DOI: 10.1016/j.tre.2023.103131](https://doi.org/10.1016/j.tre.2023.103131)

```bibtex
@article{P0278,
  author = {Du, Jianhui and Zhang, Zhiqin and Wang, Xu and Lau, Hoong Chuin},
  title = {{A hierarchical optimization approach for dynamic pickup and delivery problem with LIFO constraints}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {175},
  pages = {103131},
  doi = {10.1016/j.tre.2023.103131},
  url = {https://doi.org/10.1016/j.tre.2023.103131}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103131) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103131)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 小、中、大三档及实证数据，分别存放在 small、medium、large 和 real 目录 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在题目目录内运行 `python generator.py --help` 查看实例生成参数。求解程序位于 `solver_code/`，可行性检查入口是 [check_feasibility.py](solver_code/check_feasibility.py)。


<!-- benchmark:standard-submission:start -->
在仓库根目录用 [prepare.py](../../../prepare.py) 选择题号、规模和实例号。使用它输出的 `solution_template.json`。优先使用实例目录或 `solutions/<规模>/<实例号>/` 中的专用模板，其次使用[题目根模板](solution_template.json)。按模板填写决策，保留对应实例的哈希值。若模板带有 `template` 标记，请在提交前移除。
<!-- benchmark:standard-submission:end -->

## 实测订单实例

[华为 ICAPS 厂际物流基准的 50 单实例与最新独立验算](empirical_data/P0278_I011/revision-01/README.md)使用脱敏业务来源的取送工厂、货量和时窗，以及模拟器定义的车队起点。[首次归档与原始输入](empirical_data/P0278_I011/README.md)
