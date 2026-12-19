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

## Receiving customers in the large instances

Each customer ID in `C` has its own original truck service duration `VT[i]`, start `b[i]`, finish `e[i]`, stop participation and pairwise operation-order decisions. Several recipients may share the same loading address. Every additional recipient is a distinct ground-only customer in `C_T`. The physical address mapping `receiver_sites.site_of` indexes their road travel, delivery travel and endurance tables at the original sites. The current generator calibrates the original active and inactive endurance entries from its archived schedule before adding recipients. The checker evaluates all customer-indexed original equations including travel, handling order and endurance. It reports the complete mathematical dimensions separately from the Gurobi relaxation used for its bound.
