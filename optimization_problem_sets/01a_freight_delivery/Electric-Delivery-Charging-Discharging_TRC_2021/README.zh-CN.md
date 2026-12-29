# 分时电价下的电动车配送与充放电安排

[English](README.md) · **简体中文**

**P0363** · 货运与配送调度

能源与基础设施。按分时电价安排车辆充电及向外放电。

**论文原名：** Electric vehicle routing with charging/discharging under time-variant electricity prices

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

配送运营者联合安排电动车客户访问路线与白天充放电活动，利用分时买卖电价控制净电费。车辆从满电满载状态出发，需要在客户时间窗内完成配送，同时满足载重、电池容量以及站点充放电与行驶之间的时间衔接。路线和每个充放电时段都须保持真实的电量守恒，避免超充或负电量。费用包括白天购电，扣除卖电收益，再加车辆回仓并结束白天活动后的夜间补满费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Lin, Bo; Ghaddar, Bissan; Nathwani, Jatin. (2021). Electric vehicle routing with charging/discharging under time-variant electricity prices. Transportation Research Part C: Emerging Technologies, 130, Article 103285. [DOI: 10.1016/j.trc.2021.103285](https://doi.org/10.1016/j.trc.2021.103285)

```bibtex
@article{P0363,
  author = {Lin, Bo and Ghaddar, Bissan and Nathwani, Jatin},
  title = {{Electric vehicle routing with charging/discharging under time-variant electricity prices}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {130},
  pages = {103285},
  doi = {10.1016/j.trc.2021.103285},
  url = {https://doi.org/10.1016/j.trc.2021.103285}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2021.103285) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2021.103285)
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


大实例为同一条电动配送线路保留客户时间窗、车辆载荷、电量和逐时充放电决策。--size 指定客户数，--periods 指定交易时段数，--charging-stations 指定公共充电点数。每个时段结束时的电量均须满足电池容量上下限。检查器逐项回放车辆决策、充放电时段与选中的行驶弧。default_zero_named_v1 的 nonzero_values 列出非零原变量，其余注册坐标取零。
