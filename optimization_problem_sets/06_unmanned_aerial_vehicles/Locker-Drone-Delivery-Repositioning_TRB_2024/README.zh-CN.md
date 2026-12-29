# 安排包裹柜配送与无人机空载调位

[English](README.md) · **简体中文**

**P0408** · 无人机

**论文原名：** Minimizing the total travel distance for the locker-based drone delivery: A branch-and-cut-based method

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

无人机运营者要在包裹柜站点之间完成一组已指定的载货配送任务，并安排必要的空载调位。各站初始无人机数量和停车容量不同，调位既要保障后续任务有机可用，也不能使任一时刻停放数量越界。每项载货任务必须执行一次，同一架无人机的任务不得重叠，并满足释放时间、装卸和飞行耗时。由于载货里程固定，运营者主要希望减少额外空载飞行里程。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Zhu, Waiming; Hu, Xiaoxuan; Pei, Jun; Pardalos, Panos M. (2024). Minimizing the total travel distance for the locker-based drone delivery: A branch-and-cut-based method. Transportation Research Part B: Methodological, 184, Article 102950. [DOI: 10.1016/j.trb.2024.102950](https://doi.org/10.1016/j.trb.2024.102950)

```bibtex
@article{P0408,
  author = {Zhu, Waiming and Hu, Xiaoxuan and Pei, Jun and Pardalos, Panos M.},
  title = {{Minimizing the total travel distance for the locker-based drone delivery: A branch-and-cut-based method}},
  journal = {Transportation Research Part B: Methodological},
  year = {2024},
  volume = {184},
  pages = {102950},
  doi = {10.1016/j.trb.2024.102950},
  url = {https://doi.org/10.1016/j.trb.2024.102950}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trb.2024.102950) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trb.2024.102950)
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


大实例把同一组无人机可访问的柜点扩展到一千个以上。每个包裹投送任务由唯一编号标识。两点坐标的欧氏距离除以 `coordinate_divisor` 后向上取整得到米数，再除以 1,000 换算为千米。目标值仅累计空载距离。空载飞行须满足连通性约束，调度方案还须满足任务释放时间、停机容量和任务覆盖要求。
