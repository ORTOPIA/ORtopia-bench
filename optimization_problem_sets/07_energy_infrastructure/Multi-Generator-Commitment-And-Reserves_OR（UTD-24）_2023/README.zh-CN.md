# 满足负荷及备用要求的发电机组运行安排

[English](README.md) · **简体中文**

**P0069** · 能源与基础设施

**论文原名：** On the Structure of Decision Diagram-Representable Mixed-Integer Programs with Application to Unit Commitment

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

电力运营者需要安排多台发电机组在连续时段内的开停机、实际出力和可用发电能力，使系统能够覆盖负荷与备用需求。计划必须衔接既定初始状态，并遵守机组出力范围、爬坡能力和规定的连续开停机要求。启动费用还会受到此前停机时长的影响。运营者通过协调各机组的运行，降低整个计划期间的固定运行、发电和启动总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Salemi, Hosseinali; Davarnia, Danial. (2023). On the Structure of Decision Diagram–Representable Mixed-Integer Programs with Application to Unit Commitment. Operations Research, 71(6), 1943–1959. [DOI: 10.1287/opre.2022.2353](https://doi.org/10.1287/opre.2022.2353)

```bibtex
@article{P0069,
  author = {Salemi, Hosseinali and Davarnia, Danial},
  title = {{On the Structure of Decision Diagram--Representable Mixed-Integer Programs with Application to Unit Commitment}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {1943--1959},
  doi = {10.1287/opre.2022.2353},
  url = {https://doi.org/10.1287/opre.2022.2353}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2022.2353) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2022.2353)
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

三个大实例分别在四个连续时段调度 125,001、125,002 和 125,003 台机组。每台机组有独立报价和容量上限，各时段的开停机和出力共同满足系统供电、备用和跨时段爬坡约束。运行生成器时，`--units` 指定机组数。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
