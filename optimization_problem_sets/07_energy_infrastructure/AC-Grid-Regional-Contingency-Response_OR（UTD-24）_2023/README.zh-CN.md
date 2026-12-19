# 含线路与变压器的正常及事故工况联合交流调度

[English](README.md) · **简体中文**

**P0439** · 能源与基础设施

**论文原名：** A Decomposition Algorithm with Fast Identification of Critical Contingencies for Large-Scale Security-Constrained AC-OPF

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 9 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 9 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 9 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 9 页](assets/mathematical_model_zh/page-04.svg)

![数学模型，第 5 页，共 9 页](assets/mathematical_model_zh/page-05.svg)

![数学模型，第 6 页，共 9 页](assets/mathematical_model_zh/page-06.svg)

![数学模型，第 7 页，共 9 页](assets/mathematical_model_zh/page-07.svg)

![数学模型，第 8 页，共 9 页](assets/mathematical_model_zh/page-08.svg)

![数学模型，第 9 页，共 9 页](assets/mathematical_model_zh/page-09.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

电网运营者同时安排正常运行与全部给定单设备事故后的状态，网络包含发电机、交流线路和变压器。事故影响区域内的在线机组参与有功调整，其他机组保持正常有功输出；各在线机组还通过无功响应维持电压。计划须遵循完整交流潮流、设备出力、电压及支路限额要求，允许按分段费用计入供需失配和过载。目标是权衡正常发电费用与正常、事故工况的违规处罚。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Curtis, Frank E.; Molzahn, Daniel K.; Tu, Shenyinying; Wächter, Andreas; Wei, Ermin; Wong, Elizabeth. (2023). A Decomposition Algorithm with Fast Identification of Critical Contingencies for Large-Scale Security-Constrained AC-OPF. Operations Research, 71(6), 2031–2044. [DOI: 10.1287/opre.2023.2453](https://doi.org/10.1287/opre.2023.2453)

```bibtex
@article{P0439,
  author = {Curtis, Frank E. and Molzahn, Daniel K. and Tu, Shenyinying and W{\"{a}}chter, Andreas and Wei, Ermin and Wong, Elizabeth},
  title = {{A Decomposition Algorithm with Fast Identification of Critical Contingencies for Large-Scale Security-Constrained AC-OPF}},
  journal = {Operations Research},
  year = {2023},
  volume = {71},
  number = {6},
  pages = {2031--2044},
  doi = {10.1287/opre.2023.2453},
  url = {https://doi.org/10.1287/opre.2023.2453}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2023.2453) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2023.2453) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2023.2453) · [INFORMS 期刊官网](https://pubsonline.informs.org/toc/opre/71/6)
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

采用已核对的所选单部件事故模型及明确的变压器公式修订；全部给定事故在一个模型中联合优化。

构造顺序：冻结基础数据，构造完整可行见证，再设置较紧的可调约束，最后逐式校验及检查约束有效性。公开 `instance.json` 不包含构造见证或解；对应结果单独保存在 `solution.json`。

本题10个结果均取得原生可行解，在独立校验后停止，保留 `INTERRUPTED` 状态；通过可行性验收，不声称最优性证明。

运行 `python generator.py --help` 查看生成、求解及校验参数。生成默认不调用优化器；显式求解需要安装 `gurobipy` 并配置有效许可证。

```shell
python generator.py --output-dir generated --scale all --seed 20261113
python generator.py --check --instance data_instances/small/I001/instance.json --solution data_instances/small/I001/solution.json
```


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

三个大实例分别在同一张 708、709、710 母线电网上模拟全部 1,417、1,419、1,421 个单设备故障，共享一个基态。即使剔除故障发电机所在母线，也有 1,002,528、1,005,362、1,008,200 个故障后可调电纳。每个计入的设置都有非空可行区间，附近在线发电机可同步改变无功出力，保持原交流平衡。生成器固定原始设备数据后求解非线性交流潮流，再按这些工况校准设备限值。Gurobi 在已求出的交流状态上优化原模型的控制子问题，返回整网可行解。各例均未证明全局最优。提交的电压、相角、基态有功、调节量、电纳以及可选无功出力支持普通数组，也支持带形状的小端 float64 压缩数组。工况按基态在先、故障标识的字典序在后，母线按编号从 1 递增。独立验解程序逐一检查母线平衡、线路和变压器复数潮流、额定值、故障响应、成本与罚项。
