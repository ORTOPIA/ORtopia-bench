# 设备故障下的配电网分阶段运行与储能规划

[English](README.md) · **简体中文**

**P0436** · 能源与基础设施

**论文原名：** Optimal Power Flow in Distribution Networks under N − 1 Disruptions: A Multi-stage Stochastic Programming Approach

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 6 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 6 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 6 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 6 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 6 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 6 页](assets/mathematical_model_zh/page-06.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

三个大实例在原 13 母线配电网、17 类设备故障和同一棵六期信息树上优化储能投资与调度。每个原储能站分别安装 50、52、54 台独立计量的变流器。各台设备按额定容量独立调度，共担本站负荷。相同比例的充放电和成本参数允许 Gurobi 对站内设备精确聚合，然后逐台还原全部设置。提交支持普通数值数组，也支持带形状的小端 float64 压缩数组。即使两台设备的改动保持总出力不变，公开检查器仍逐台验证逆变器容量、效率、库存和跨情景继承关系。

配电网规划者首先确定储能设备的安装功率容量，并为正常运行及后续可能发生的线路或发电机故障制定分阶段运行计划。故障恢复后还可能出现新的故障，后续安排只能依据已经观察到的历史，并继承当时的发电量、电池电量和已装容量。各阶段须满足供需平衡、线路与电压限制、机组爬坡和储能能量要求。目标是降低一次性储能投资与随机故障过程中的期望运行及供需失配费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yang, Haoxiang; Nagarajan, Harsha. (2022). Optimal Power Flow in Distribution Networks Under N – 1 Disruptions: A Multistage Stochastic Programming Approach. INFORMS Journal on Computing, 34(2), 690–709. [DOI: 10.1287/ijoc.2021.1080](https://doi.org/10.1287/ijoc.2021.1080)

```bibtex
@article{P0436,
  author = {Yang, Haoxiang and Nagarajan, Harsha},
  title = {{Optimal Power Flow in Distribution Networks Under N -- 1 Disruptions: A Multistage Stochastic Programming Approach}},
  journal = {INFORMS Journal on Computing},
  year = {2022},
  volume = {34},
  number = {2},
  pages = {690--709},
  doi = {10.1287/ijoc.2021.1080},
  url = {https://doi.org/10.1287/ijoc.2021.1080}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2021.1080) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2021.1080) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2021.1080)
<!-- benchmark:paper-citation:end -->


| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模3例、中规模4例、大规模3例与对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解代码、校验器和来源清单 |

模型采用已确认的执行澄清：区分当前与下一事故、给定初始电量、按线路方向计算净流量，并将规划期以外的续期价值设为零。

构造顺序：冻结基础数据，构造完整可行见证，再设置较紧的可调约束，最后逐式校验及检查约束有效性。公开 `instance.json` 不包含构造见证或解；对应结果单独保存在 `solution.json`。

本题10个结果均为 Gurobi `OPTIMAL`，并通过独立原式校验。

运行 `python generator.py --help` 查看生成、求解及校验参数。生成默认不调用优化器；显式求解需要安装 `gurobipy` 并配置有效许可证。

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
