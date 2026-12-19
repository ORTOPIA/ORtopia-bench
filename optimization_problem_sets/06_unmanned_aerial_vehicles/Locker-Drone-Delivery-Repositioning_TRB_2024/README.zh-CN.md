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

![数学模型，第 1 页，共 2 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 2 页](assets/mathematical_model_zh/page-02.svg)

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


大实例把同一组无人机可访问的柜点扩展到一千个以上。每个包裹投送任务由唯一编号标识。生成器根据柜点坐标计算欧氏飞行距离，通过连通流实施原来的空飞割约束，并逐航段核对起飞、到达、停车容量、任务覆盖和目标值。
