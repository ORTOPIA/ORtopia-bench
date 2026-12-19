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

![P0364 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

交通管理者为分区路网选择协同信号控制策略，车辆需求随机到达，道路储存空间有限，下游拥堵会阻止上游继续放行。各区域依据本地与邻区观测，在优先释放拥挤进口和按既定相位轮转之间选择。控制须满足最短和最长绿灯、黄灯与全红过渡，并保留所有已生成但尚未进入路网的车辆。目标是在给定评估样本中降低平均路内排队，同时记录起点积压和未完成行程。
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
