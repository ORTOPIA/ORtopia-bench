# 考虑设备故障响应的电网交流运行安排

[English](README.md) · **简体中文**

**P0104** · 能源与基础设施

**论文原名：** An ADMM-Based Distributed Optimization Method for Solving Security-Constrained AC Optimal Power Flow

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

电力运营者需要同时考虑正常运行与设备故障情景，安排发电设定、母线电压及故障后的响应。方案必须反映交流网络中的有功与无功潮流、可用设备和机组出力范围，故障时按给定规则调整出力与电压控制模式。供需偏差和线路、变压器过载可计入惩罚费用。运营者希望平衡正常发电成本与各情景下的偏差和过载代价。
<!-- benchmark:scenario-summary:end -->


同一张 32 节点电网采用一个日前调度，并针对每条线路的单一故障调节各台机组。每个节点分别有 1,024、1,025、1,026 台可独立调节的机组。求解器检查交流网络平衡、事故后限值和机组无功分配。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,047,552、1,048,576、1,049,600 个。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Gholami, Amin; Sun, Kaizhao; Zhang, Shixuan; Sun, Xu Andy. (2023). An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow. Operations Research, 71(6), 2045–2060. [DOI: 10.1287/opre.2023.2486](https://doi.org/10.1287/opre.2023.2486)

```bibtex
@article{P0104,
  author = {Gholami, Amin and Sun, Kaizhao and Zhang, Shixuan and Sun, Xu Andy},
  title = {{An ADMM-Based Distributed Optimization Method for Solving Security-Constrained Alternating Current Optimal Power Flow}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2045--2060},
  doi = {10.1287/opre.2023.2486},
  url = {https://doi.org/10.1287/opre.2023.2486}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2023.2486) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2023.2486) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2023.2486)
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
