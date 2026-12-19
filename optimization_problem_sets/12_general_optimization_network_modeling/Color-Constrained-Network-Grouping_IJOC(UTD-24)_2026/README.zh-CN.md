# 选择颜色不重复的连通群组及其边界

[English](README.md) · **简体中文**

**P0435** · 通用优化与网络建模

**论文原名：** Branch-and-Cut Algorithms for Colorful Components Problems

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

网络分析人员在一个按颜色区分类别的无向网络中选择连通群组，并识别与其相邻的外部边界成员。所选群组内每种颜色最多出现一次，边界上出现的颜色必须在群组内有代表；群组及其余网络都需保持连通。方案还要排除不满足给定内部连通强度与跨边界连接比较要求的群组。目标是在保留这些结构条件的同时，使所选群组与边界之间的连接尽可能多。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Archetti, Claudia; Cerulli, Martina; Sorgente, Carmine. (2026). Branch-and-Cut Algorithms for Colorful Components Problems. INFORMS Journal on Computing, 38(3), 693–709. [DOI: 10.1287/ijoc.2024.0927](https://doi.org/10.1287/ijoc.2024.0927)

```bibtex
@article{P0435,
  author = {Archetti, Claudia and Cerulli, Martina and Sorgente, Carmine},
  title = {{Branch-and-Cut Algorithms for Colorful Components Problems}},
  journal = {INFORMS Journal on Computing},
  year = {2026},
  volume = {38},
  number = {3},
  pages = {693--709},
  doi = {10.1287/ijoc.2024.0927},
  url = {https://doi.org/10.1287/ijoc.2024.0927}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2024.0927) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2024.0927)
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


大实例延用原生成器中的“团及一个外围顶点”图族，用顶点集合和外围邻居精确表示全部边与诱导子图。Gurobi 用有向符号流保证原无环性和森林边数；独立检查逐边验证二元决策、双树、颜色以及所选集合的实际边连通度。
