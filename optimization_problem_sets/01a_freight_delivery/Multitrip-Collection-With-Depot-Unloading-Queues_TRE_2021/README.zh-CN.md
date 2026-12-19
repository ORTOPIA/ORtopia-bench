# 带客户时间窗与车场卸货排队的多趟收集运输

[English](README.md) · **简体中文**

**P0094** · 货运与配送调度

**论文原名：** The multi-trip vehicle routing problem with time windows and unloading queue at depot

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

收集运输车队需要在客户允许的时间窗内取货，并多次返回车场卸货。计划不仅决定每趟访问顺序和出发时间，还要预约连续的卸货时隙；车辆从出发到等待并完成卸货期间一直被占用。车辆装载量、同时可用车辆数和同时卸货的位置数均有限，每个客户必须恰好服务一次。运营者希望在完成全天收集任务的同时，使总行驶距离尽可能短。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 大实例与卸货调度

三个实例各有一个仓库，收货点沿同一条环路排列。每 16 个站点中有 3 家早间客户，每家装一单位货，另外 13 家晚间客户各装满一辆车。早间可单独收货，也可连续收取两个相邻站点。车辆回库后一直占用至卸货结束，随后可再次出车。早班车推迟卸货会占用晚高峰的车辆或卸货位。

| 实例 | 客户覆盖等式 | 可改变的早间行程与卸货列 | Gurobi 二元列 | Gurobi 约束 |
| --- | ---: | ---: | ---: | ---: |
| I001 | 1,000,000 | 1,312,500 | 2,125,000 | 1,000,009 |
| I002 | 1,000,016 | 1,312,521 | 2,125,034 | 1,000,025 |
| I003 | 1,000,032 | 1,312,542 | 2,125,068 | 1,000,041 |

每条客户覆盖等式都能单独检验：在全单客户行程中去掉一趟车，仅该客户漏收。Gurobi 实载式 (44)–(48) 的完整非支配行程集，含晚间必选列、5 条车队事件约束和 4 条卸货时段约束。每个早间三客户组至多选择一对，在全单客户里程上减去每组两种邻接组合中的最大节省量，得到全局距离下界。已验证的共同车队排班达到此界。

提交 `collection_vector` 和原始总里程 `objective`。位序按卸货时段、客户访问顺序、组号排列，之后依客户编号列出晚间行程。输入的 `columns` 说明完整顺序。也可通过 `tools/solution_io.py` 提交全部具名二元变量 `theta[0]` 至 `theta[列数−1]`。从本题目录运行 `python generator.py --scale large --collection-wheel --size 1000000 --seed 20260995 --time-limit 3600 --out generated/I001` 可复现首例。后两例的客户数每次增加 16，种子每次加 1。

## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Huang, Nan; Li, Jiliu; Zhu, Wenbin; Qin, Hu. (2021). The multi-trip vehicle routing problem with time windows and unloading queue at depot. Transportation Research Part E: Logistics and Transportation Review, 152, Article 102370. [DOI: 10.1016/j.tre.2021.102370](https://doi.org/10.1016/j.tre.2021.102370)

```bibtex
@article{P0094,
  author = {Huang, Nan and Li, Jiliu and Zhu, Wenbin and Qin, Hu},
  title = {{The multi-trip vehicle routing problem with time windows and unloading queue at depot}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2021},
  volume = {152},
  pages = {102370},
  doi = {10.1016/j.tre.2021.102370},
  url = {https://doi.org/10.1016/j.tre.2021.102370}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2021.102370) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2021.102370)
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
