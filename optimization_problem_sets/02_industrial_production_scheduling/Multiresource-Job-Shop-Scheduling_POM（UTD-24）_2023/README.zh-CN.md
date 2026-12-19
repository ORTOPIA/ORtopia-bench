# 多资源协同作业排程

[English](README.md) · **简体中文**

**P0075** · 工业生产、作业调度

**论文原名：** On the Multiresource Flexible Job-Shop Scheduling Problem with Arbitrary Precedence Graphs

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

制造车间需要为多道存在先后关系的工序选择设备和其他资源，并安排开始时间。每道工序必须从每类必需资源中各选一个，同一实际资源不能重复充当两类资源；选中的资源需要同时投入并共同占用到工序结束。排程既要等待所有前序工序完成，又要避免不同工序争用同一资源，最终尽可能缩短全部作业完成所需的时间。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Kasapidis, Gregory A.; Dauzère‐Pérès, Stéphane; Paraskevopoulos, Dimitris C.; Repoussis, Panagiotis P.; Tarantilis, Christos D. (2023). On the multiresource flexible job‐shop scheduling problem with arbitrary precedence graphs. Production and Operations Management, 32(7), 2322–2330. [DOI: 10.1111/poms.13977](https://doi.org/10.1111/poms.13977)

```bibtex
@article{P0075,
  author = {Kasapidis, Gregory A. and Dauz{\`{e}}re‐P{\'{e}}r{\`{e}}s, St{\'{e}}phane and Paraskevopoulos, Dimitris C. and Repoussis, Panagiotis P. and Tarantilis, Christos D.},
  title = {{On the multiresource flexible job‐shop scheduling problem with arbitrary precedence graphs}},
  journal = {Production and Operations Management},
  year = {2023},
  volume = {32},
  number = {7},
  pages = {2322--2330},
  doi = {10.1111/poms.13977},
  url = {https://doi.org/10.1111/poms.13977}
}
```

来源：[DOI / 出版页](https://doi.org/10.1111/poms.13977) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1111/poms.13977)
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
