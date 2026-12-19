<a name="english"></a>

# Individual Marketing Allocation under Group Policies

[English](#english) · [简体中文](#chinese)

**P0045** · Finance and Business

**Source paper:** Optimizing Scalable Targeted Marketing Policies with Constraints

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0045 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A marketing manager allocates activities and their intensity to individuals, allowing fractional or probabilistic assignments rather than only all-or-nothing choices. Individuals may belong to overlapping policy groups. Each group has contact and resource-use requirements, and limits govern differences in average contact intensity and effects between groups. Individuals also have caps on their total intervention intensity. The manager must satisfy these personal and group policies through one consistent allocation while maximizing the expected benefit of the marketing activities.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Lu, Haihao; Simester, Duncan; Zhu, Yuting. (2025). Optimizing Scalable Targeted Marketing Policies with Constraints. Marketing Science, 44(5), 1082–1103. [DOI: 10.1287/mksc.2023.0640](https://doi.org/10.1287/mksc.2023.0640)

```bibtex
@article{P0045,
  author = {Lu, Haihao and Simester, Duncan and Zhu, Yuting},
  title = {{Optimizing Scalable Targeted Marketing Policies with Constraints}},
  journal = {Marketing Science},
  year = {2025},
  volume = {44},
  number = {5},
  pages = {1082--1103},
  doi = {10.1287/mksc.2023.0640},
  url = {https://doi.org/10.1287/mksc.2023.0640}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/mksc.2023.0640) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/mksc.2023.0640)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 群体政策约束下的个性化营销

[English](#english) · [简体中文](#chinese)

**P0045** · 金融与商业

**论文原名：** Optimizing Scalable Targeted Marketing Policies with Constraints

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

营销管理者需要决定为每个对象实施哪些活动以及实施强度，允许按份额或概率分配，而非只能全做或不做。对象可能同时属于多个政策群体，每个群体都有接触量和资源使用范围要求，群体之间的平均接触强度及效果差距也受到限制。每个人还能接受的干预总量有限。管理者要用同一套分配兼顾这些个体和群体政策，在满足限制的同时提高预计营销收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Lu, Haihao; Simester, Duncan; Zhu, Yuting. (2025). Optimizing Scalable Targeted Marketing Policies with Constraints. Marketing Science, 44(5), 1082–1103. [DOI: 10.1287/mksc.2023.0640](https://doi.org/10.1287/mksc.2023.0640)

```bibtex
@article{P0045,
  author = {Lu, Haihao and Simester, Duncan and Zhu, Yuting},
  title = {{Optimizing Scalable Targeted Marketing Policies with Constraints}},
  journal = {Marketing Science},
  year = {2025},
  volume = {44},
  number = {5},
  pages = {1082--1103},
  doi = {10.1287/mksc.2023.0640},
  url = {https://doi.org/10.1287/mksc.2023.0640}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/mksc.2023.0640) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/mksc.2023.0640)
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
