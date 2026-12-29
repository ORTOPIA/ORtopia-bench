# 在道路容量有限时协同控制各区域交通信号

[English](README.md) · **简体中文**

**P0364** · 道路规划与车辆控制

**论文原名：** Adaptive Traffic Signal Control for large-scale scenario with Cooperative Group-based Multi-agent reinforcement learning

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0364 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0364 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

交通管理者为分区路网选择协同信号控制策略，车辆需求随机到达，道路储存空间有限，下游拥堵会阻止上游继续放行。各区域依据本地与邻区观测，可选择优先放行车辆密度最高的进口道，也可按既定相位轮转。密度为路段车辆数除以路段长度与车道数的乘积。控制须满足最短和最长绿灯、黄灯与全红过渡，并保留所有已生成但尚未进入路网的车辆。目标是在给定评估样本中降低平均路内排队，同时记录起点积压和未完成行程。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Tong; Cao, Jiahua; Hussain, Azhar. (2021). Adaptive Traffic Signal Control for large-scale scenario with Cooperative Group-based Multi-agent reinforcement learning. Transportation Research Part C: Emerging Technologies, 125, Article 103046. [DOI: 10.1016/j.trc.2021.103046](https://doi.org/10.1016/j.trc.2021.103046)

```bibtex
@article{P0364,
  author = {Wang, Tong and Cao, Jiahua and Hussain, Azhar},
  title = {{Adaptive Traffic Signal Control for large-scale scenario with Cooperative Group-based Multi-agent reinforcement learning}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2021},
  volume = {125},
  pages = {103046},
  doi = {10.1016/j.trc.2021.103046},
  url = {https://doi.org/10.1016/j.trc.2021.103046}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2021.103046) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2021.103046)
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
