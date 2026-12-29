# 允许灵活停靠的卡车多无人机配送

[English](README.md) · **简体中文**

**P0191** · 无人机

仓储、物流、供应链。安排地面卡车的配送路径或停靠点，与无人机服务的客户和飞行任务衔接。

**论文原名：** Collaborative truck multi-drone routing and scheduling problem: Package delivery with flexible launch and recovery sites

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

配送团队使用一辆卡车和多架无人机，并可在客户地点之外选择候选停靠点。团队需要确定卡车停靠顺序、客户由卡车还是无人机服务，以及无人机发射、回收和卡车服务的先后时刻。仅适合卡车的客户必须由卡车访问，其余客户也只能服务一次。安排须满足无人机续航、相邻停靠区间的任务衔接和共享操作时间要求，使卡车及全部无人机尽早完成配送。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Salama, Mohamed R.; Srinivas, Sharan. (2022). Collaborative truck multi-drone routing and scheduling problem: Package delivery with flexible launch and recovery sites. Transportation Research Part E: Logistics and Transportation Review, 164, Article 102788. [DOI: 10.1016/j.tre.2022.102788](https://doi.org/10.1016/j.tre.2022.102788)

```bibtex
@article{P0191,
  author = {Salama, Mohamed R. and Srinivas, Sharan},
  title = {{Collaborative truck multi-drone routing and scheduling problem: Package delivery with flexible launch and recovery sites}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2022},
  volume = {164},
  pages = {102788},
  doi = {10.1016/j.tre.2022.102788},
  url = {https://doi.org/10.1016/j.tre.2022.102788}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2022.102788) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2022.102788)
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

## 大实例中的收货客户

客户集合 `C` 中的每个收货人都有独立的卡车服务时长 `VT[i]`，并分别确定开始时刻 `b[i]`、结束时刻 `e[i]`、停靠安排及与其他操作的先后顺序。多个收货人可以共用一个地址。每个新增收货人都属于仅由卡车服务的客户集合 `C_T`。地址映射 `receiver_sites.site_of` 用于查找对应地点的行驶时间、配送时间和续航参数。
