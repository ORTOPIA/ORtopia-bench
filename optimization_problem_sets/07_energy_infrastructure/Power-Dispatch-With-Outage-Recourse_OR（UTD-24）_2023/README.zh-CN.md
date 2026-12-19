# 统筹三台发电机的正常运行与一次故障响应

[English](README.md) · **简体中文**

**P0210** · 能源与基础设施

**论文原名：** A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems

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

电力调度人员为三台发电机统筹正常运行和一次指定故障下的出力。正常状态必须完整满足需求；故障发生后，第一台停机，第二台维持原出力，第三台可在容量范围内调整，仍不足的部分作为缺供。正常出力安排因而决定故障时能够获得多少供电支持。调度需要在正常发电费用与故障缺供代价之间权衡，兼顾平时的经济性和这次故障下的供电表现，使总费用最低。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Petra, Cosmin G.; Aravena, Ignacio. (2023). A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems. Operations Research, 71(6), 2015–2030. [DOI: 10.1287/opre.2022.0229](https://doi.org/10.1287/opre.2022.0229)

```bibtex
@article{P0210,
  author = {Petra, Cosmin G. and Aravena, Ignacio},
  title = {{A Surrogate-Based Asynchronous Decomposition Technique for Realistic Security-Constrained Optimal Power Flow Problems}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2015--2030},
  doi = {10.1287/opre.2022.0229},
  url = {https://doi.org/10.1287/opre.2022.0229}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.0229) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.0229)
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

## 大实例的决策与验解

全部机组在一条母线上共同满足同一负荷。大实例改变可调度机组数，并列出两台较大机组各自单独退出的事故。所有机组的正常出力具有双向调节余量，事故发生后指定备用机组可补足缺口。生成器用 Gurobi 求解完整二次模型。`outage_dispatch` 提交正常出力 `base`，以及按输入事故顺序给出的 `delta` 和 `shortage`。
