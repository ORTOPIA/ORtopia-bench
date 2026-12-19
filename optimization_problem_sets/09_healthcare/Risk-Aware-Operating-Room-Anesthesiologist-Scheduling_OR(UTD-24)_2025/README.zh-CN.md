# 考虑手术时长不确定性的手术室与麻醉师安排

[English](README.md) · **简体中文**

**P0087** · 医疗

**论文原名：** Stochastic Optimization Approaches for an Operating Room and Anesthesiologist Scheduling Problem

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

医院需要在手术时长尚未确定前，为每台手术分配麻醉师和手术室，确定计划开始时间及共享资源的使用顺序，并决定开启哪些手术室、是否额外召集人员。不同手术时长情景会带来等待、空闲和加班，实际开始时间可以相应调整。医院希望在满足人员资格、资源分配与时间先后要求的同时，平衡资源投入费用和高损失情景下的运行风险。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Tsang, Man Yiu; Shehadeh, Karmel S.; Curtis, Frank E.; Hochman, Beth R.; Brentjens, Tricia E. (2025). Stochastic Optimization Approaches for an Operating Room and Anesthesiologist Scheduling Problem. Operations Research, 73(3), 1430–1458. [DOI: 10.1287/opre.2022.0258](https://doi.org/10.1287/opre.2022.0258)

```bibtex
@article{P0087,
  author = {Tsang, Man Yiu and Shehadeh, Karmel S. and Curtis, Frank E. and Hochman, Beth R. and Brentjens, Tricia E.},
  title = {{Stochastic Optimization Approaches for an Operating Room and Anesthesiologist Scheduling Problem}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {3},
  pages = {1430--1458},
  doi = {10.1287/opre.2022.0258},
  url = {https://doi.org/10.1287/opre.2022.0258}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.0258) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.0258)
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
