# 供应商与零售商的利润分享、批发定价与容量规划问题

[English](README.md) · **简体中文**

**P0456** · 仓储与供应链规划

跨领域研究：金融与商业。

**论文原名：** Profit Sharing Agreements in Decentralized Supply Chains: A Distributionally Robust Approach

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

零售商先提出利润分享安排，供应商响应批发价格，零售商再决定容量；双方在共同矩信息下评估最坏情形收益。

图中数量仅为场景示意，不代表某个实例的求解结果。
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 4 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 4 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 4 页](assets/mathematical_model_zh/page-03.svg)

![数学模型，第 4 页，共 4 页](assets/mathematical_model_zh/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

零售商与供应商签订利润分享协议时，最终售价和需求都还未知。双方掌握相同的均值、方差和协方差信息，并按与这些信息相容的最坏分布衡量各自收益。零售商先提出分成比例，供应商据此报批发价，零售商再决定容量，并在预判两步响应的基础上选择使自身收益最大的协议。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Fu, Qi; Sim, Chee-Khian; Teo, Chung-Piaw. (2018). Profit Sharing Agreements in Decentralized Supply Chains: A Distributionally Robust Approach. Operations Research, 66(2), 500–513. [DOI: 10.1287/opre.2017.1677](https://doi.org/10.1287/opre.2017.1677)

```bibtex
@article{P0456,
  author = {Fu, Qi and Sim, Chee-Khian and Teo, Chung-Piaw},
  title = {{Profit Sharing Agreements in Decentralized Supply Chains: A Distributionally Robust Approach}},
  journal = {Operations Research},
  year = {2018},
  volume = {66},
  number = {2},
  pages = {500--513},
  doi = {10.1287/opre.2017.1677},
  url = {https://doi.org/10.1287/opre.2017.1677}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2017.1677) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2017.1677) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2017.1677) · [论文 PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 完整所选模型及来源限制说明 |
| [generator.py](generator.py) | 单文件实例构造、求解与校验 |
| [data_instances/README.md](data_instances/README.md#chinese) | 小规模 3 例、中规模 4 例、大规模 3 例及对应结果 |
| [problem_description/with_symbols](problem_description/with_symbols) | 中英文有符号描述 |
| [problem_description/without_symbols](problem_description/without_symbols) | 中英文无符号描述 |
| [solver_code](solver_code) | 求解器、数学检查器及来源清单 |

## 所选模型与输入范围

样例采用共同信息下的模型 M，外层合同以变换后的批发价为唯一独立决策，从同一分成关系还原容量和合同条款。样例需求方差为正且满足分母条件，闭区间端点按原模型公式（22）计算。

三个大实例还显式求解公式（3）和（4）的最坏联合分布。每例共用一份合同和一个 3×3 价格需求矩阵。I001、I002、I003 的内层线性规划分别含 1,000,001、1,000,002、1,000,003 个概率变量。它们通过总质量、平均需求、需求二阶矩三个独立等式相互约束。在外层解还原的容量 `Q` 处，两个支撑点的分布达到原分布不确定集的解析下界。可行性检查同样接受满足全部输入矩的其他分布。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install gurobipy numpy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I001。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

以下命令用一个 3600 秒预算重新构造并求解大实例 I001，在 `replay_I001` 中写入 `instance.json` 和 `solution.json`。

```shell
python generator.py --scale large --single-case I001 --seed 20260727 --time-limit 3600 --out replay_I001
```

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

内层求解使用需求的累计分布函数。将实际需求从小到大排序后，模型在每个非末端需求处选择累计概率，末端累计概率为 1。相邻累计概率必须非递减，其差给出各支撑点的概率。总概率通过末端值确定，均值和二阶矩各有一条等式。第一例的内层 Gurobi 模型实载 1,000,000 列、1,000,001 行，其中 999,999 行检查相邻累计概率。外层仍选择一个合同参数。提交分布时，可按原支撑点顺序填写 `probabilities_f64z`，也可按需求升序填写 `cdf_demand_f64z`（不含末端的 1），两者均使用小端 float64、zlib 和 Base64。

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `instance_id`、`objective_value`、`variables`。

- `variables` — `{"model_variables": {"s": null, "A": null, "U": null, "x": null, "q0": null, "t0": null, "z0": null, "y0": null, "g0": null, "alpha": null, "q": null, "p": null, "r": null, "v": null, "t": null, "z": null, "y": null, "u": null}}`

含 `ambiguity_support` 的输入还要求 `decisions.variables.worst_case_law`。其中 `probabilities_f64z` 是按输入指定支撑点顺序排列的全部概率，以小端 float64 编码成字节后经 zlib 压缩、Base64 编码。`gross_revenue` 是该分布下的期望毛收入 `Σ pᵢ Pᵢ min(Dᵢ,Q)`。顶层决策 `objective_value` 填公式（21）的零售商利润。支撑点计算和概率编码可调用 [moment_atoms、moment_pack](solver_code/source/moment_market.py)。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
