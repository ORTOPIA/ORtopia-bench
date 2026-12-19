# 有限车队下的仓库配送路线安排

[English](README.md) · **简体中文**

**P0122** · 货运与配送调度

**论文原名：** AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem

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

配送管理者需要安排有限车队，从同一仓库出发服务全部客户后返回。每位客户只能属于一条路线，车辆沿给定道路连接行驶，每条路线所配送的需求总量不能超过车辆容量。管理者同时决定实际使用多少辆车和各辆车的客户访问顺序，未使用的车辆可以闲置。在满足客户完整覆盖和装载限制的前提下，目标是使所有路线的总行驶费用尽可能低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Máximo, Vinícius R.; Cordeau, Jean-François; Nascimento, Mariá C. V. (2024). AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem. INFORMS Journal on Computing, 36(4), 974–986. [DOI: 10.1287/ijoc.2023.0106](https://doi.org/10.1287/ijoc.2023.0106)

```bibtex
@article{P0122,
  author = {M{\'{a}}ximo, Vin{\'{\i}}cius R. and Cordeau, Jean-Fran{\c{c}}ois and Nascimento, Mari{\'{a}} C. V.},
  title = {{AILS-II: An Adaptive Iterated Local Search Heuristic for the Large-Scale Capacitated Vehicle Routing Problem}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {4},
  pages = {974--986},
  doi = {10.1287/ijoc.2023.0106},
  url = {https://doi.org/10.1287/ijoc.2023.0106}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2023.0106) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2023.0106)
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
