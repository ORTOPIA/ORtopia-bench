# 依据可靠性与费用记录安排电力设备维护

[English](README.md) · **简体中文**

**P0214** · 能源与基础设施

**论文原名：** An Integrated Predictive Maintenance and Operations Scheduling Framework for Power Systems Under Failure Uncertainty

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

电力系统运营者要为指定发电机和输电线路选择维护时期，也可决定在规划期内不维护。各情景共用同一维护计划，设备故障的不确定性通过给定的完整可靠性分类进行检查，不合格计划必须排除。维护安排还须满足已提供的附加可靠性检查，运行费用则依据现有费用记录和一致性要求进行评估。目标是在满足可靠性要求的维护方案中，降低维护支出与运行费用预留的期望总额。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Okumuşoğlu, Bahar Cennet; Basciftci, Beste; Kocuk, Burak. (2024). An Integrated Predictive Maintenance and Operations Scheduling Framework for Power Systems Under Failure Uncertainty. INFORMS Journal on Computing, 36(5), 1335–1358. [DOI: 10.1287/ijoc.2022.0154](https://doi.org/10.1287/ijoc.2022.0154)

```bibtex
@article{P0214,
  author = {Okumu{\c{s}}o{\u{g}}lu, Bahar Cennet and Basciftci, Beste and Kocuk, Burak},
  title = {{An Integrated Predictive Maintenance and Operations Scheduling Framework for Power Systems Under Failure Uncertainty}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {5},
  pages = {1335--1358},
  doi = {10.1287/ijoc.2022.0154},
  url = {https://doi.org/10.1287/ijoc.2022.0154}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2022.0154) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2022.0154)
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
