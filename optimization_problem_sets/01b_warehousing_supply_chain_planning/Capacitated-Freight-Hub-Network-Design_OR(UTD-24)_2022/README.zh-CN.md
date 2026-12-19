# 枢纽开启与分服务类型的货物流分配

[English](README.md) · **简体中文**

**P0063** · 仓储与供应链规划

**论文原名：** Single Allocation Hub Location with Heterogeneous Economies of Scale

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

货运网络管理者需要从候选地点中选择枢纽，将每个发货或收货节点固定分配给一个已开启枢纽，并选择枢纽之间的运输服务类型。各起终点之间的货运需求必须通过这些分配和服务得到衔接，分配到枢纽的发货量及不同服务的运输量受到容量限制。管理者在枢纽建设、节点分配、服务启用和按货量计算的运输费用之间权衡，降低整个网络的总费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 大实例与区域货源

西部和东部各有一个候选枢纽。每个普通货源都对两个候选节点发出正货量，选择一个枢纽集货，再在铁路与公路服务间分配跨区货流。每项需求占用同一组枢纽和干线运力。关闭东部枢纽、改派某个货源到另一枢纽以及按比例分摊同一票货，都能形成不同的可行方案。实例用周期参数记录每个独立货源的货量和接入成本。

| 实例 | 货源数 | 已证可改变的跨区服务流 | Gurobi 变量 | Gurobi 约束 |
| --- | ---: | ---: | ---: | ---: |
| I001 | 250,002 | 1,000,000 | 2,500,028 | 1,750,022 |
| I002 | 250,003 | 1,000,004 | 2,500,038 | 1,750,029 |
| I003 | 250,004 | 1,000,008 | 2,500,048 | 1,750,036 |

Gurobi 完整载入原式 M1–M11，包括枢纽自分配、对角货流和全部服务启用变量。矩阵规模在预求解前读取。对每个货源，单分配行 M2、两条发送平衡 M6 以及一条接收平衡 M7 线性无关；首例仅此子集就有 1,000,008 行。可变流量的证明只使用非候选货源向另一枢纽运送的正货量。同一货源可改由西部或东部集货，再在两种实际服务间调节货量。最优性验证枚举候选枢纽和跨区服务的开关组合，分别放宽运力求取运输与接入成本下界，最后核对达到全局下界的完整运力方案。

提交 `hub_primal` 和费用 `objective`。向量由小端 float64 的 `x[i,k]`、`z[s,k,l]` 和 `y[s,i,k,l]` 三段按行展开，随后 zlib 压缩并用 Base64 编码。可通过 `tools/solution_io.py` 提交同一方案的所有具名值，如 `x_2_1`、`z_rail_0_1` 和 `y_road_2_1_0`。在本题目录运行 `python generator.py --level large --regional-hubs --size 250002 --seed 20260631 --time-limit 3600 --out generated/I001` 复现首例；后两例依次将规模和种子加 1。

## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Rostami, Borzou; Chitsaz, Masoud; Arslan, Okan; Laporte, Gilbert; Lodi, Andrea. (2022). Single Allocation Hub Location with Heterogeneous Economies of Scale. Operations Research, 70(2), 766–785. [DOI: 10.1287/opre.2021.2185](https://doi.org/10.1287/opre.2021.2185)

```bibtex
@article{P0063,
  author = {Rostami, Borzou and Chitsaz, Masoud and Arslan, Okan and Laporte, Gilbert and Lodi, Andrea},
  title = {{Single Allocation Hub Location with Heterogeneous Economies of Scale}},
  journal = {Operations Research},
  year = {2022},
  volume = {70},
  number = {2},
  pages = {766--785},
  doi = {10.1287/opre.2021.2185},
  url = {https://doi.org/10.1287/opre.2021.2185}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2021.2185) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2021.2185)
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

[历史澳大利亚邮政网络的全部 200 区实例](empirical_data/P0063_I012/README.md)保留归一化有向邮流，采用作者设定的开设成本、容量和分段运价。可行双枢纽方案的成本上界为 235425.397575，完整决策域的下界为 222616.089822。
