<a name="english"></a>

# Producer Wholesale Pricing and Retailer Purchasing with Financial Hedging

[English](#english) · [简体中文](#chinese)

**P0455** · Finance and Business

Cross-domain research: Warehousing, Logistics and Supply Chains.

**Source paper:** Supply Contracts with Financial Hedging

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A producer sets a wholesale-price menu; the retailer uses observed financial information to arrange purchasing and hedging. Hedging redistributes purchasing funds across states while residual demand risk remains.

Counts in the illustration are schematic and do not represent a solved instance.
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete selected LaTeX model is compiled below, preserving its original language, notation, objective, constraints and source qualifications. The vector pages can be enlarged. [LaTeX source](mathematical_model.tex).

![Mathematical model, page 1 of 4 pages](assets/mathematical_model/page-01.svg)

![Mathematical model, page 2 of 4 pages](assets/mathematical_model/page-02.svg)

![Mathematical model, page 3 of 4 pages](assets/mathematical_model/page-03.svg)

![Mathematical model, page 4 of 4 pages](assets/mathematical_model/page-04.svg)
<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A producer commits to wholesale prices that depend on the security-price history observed at procurement. A cash-constrained retailer can trade on a self-financing basis to shift purchasing power across financial states, even though final demand remains uncertain. The producer anticipates how much the retailer will order under its expected spending limit and chooses the menu that maximizes expected operating profit.
<!-- benchmark:scenario-summary:end -->

Financial information unfolds during a single procurement period on binary trees of depths 20, 20 and 21. A separate wholesale quote can be set in each terminal financial state under the shared budget. Gurobi groups equal conditional demands, then verifies each leaf and a global dual bound. Use `--full-matrix` to construct the explicit leaf-by-leaf MIQCP. The direct decision counts for I001, I002 and I003 are at least 1,048,576, 1,048,576 and 2,097,152, respectively.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Caldentey, René; Haugh, Martin B. (2009). Supply Contracts with Financial Hedging. Operations Research, 57(1), 47–65. [DOI: 10.1287/opre.1080.0521](https://doi.org/10.1287/opre.1080.0521)

```bibtex
@article{P0455,
  author = {Caldentey, René and Haugh, Martin B.},
  title = {{Supply Contracts with Financial Hedging}},
  journal = {Operations Research},
  year = {2009},
  volume = {57},
  number = {1},
  pages = {47--65},
  doi = {10.1287/opre.1080.0521},
  url = {https://doi.org/10.1287/opre.1080.0521}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1080.0521) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1080.0521) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.1080.0521) · [Paper PDF](paper.pdf)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Complete selected model and source qualifications |
| [generator.py](generator.py) | Standalone instance construction, solving and checking |
| [data_instances/README.en.md](data_instances/README.md) | Three small, four medium and three large instances, with results |
| [problem_description/with_symbols](problem_description/with_symbols) | Chinese and English symbolic descriptions |
| [problem_description/without_symbols](problem_description/without_symbols) | Chinese and English plain-language descriptions |
| [solver_code](solver_code) | Solver, mathematical checker and source manifest |

## Selected model and input scope

Small instances I001, I002 and I003 contain 193 × 129, 193 × 129, 193 × 129 variables × constraints, respectively (hedging model including quadratic and MAX constraints).

The instances fix the procurement date and specify a complete financial tree. All states share a budget multiplier, and node-level holdings must replicate terminal hedge gains from zero initial wealth. A feasible menu is globally optimal when its profit reaches the dual upper bound.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory. Solving with Gurobi requires a valid license.

```shell
python -m pip install gurobipy
```

The generator writes graded inputs to a new directory, `new_inputs`. The solve and check examples use the supplied small instance I001.

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[Solver source](solver_code/source/05_solver.py) · [Generator source](solver_code/source/04_instance_generator.py) · [Mathematical checker](solver_code/source/publication_check.py) · [Source manifest](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## Standard submissions

All ten instances share [solution_template.json](solution_template.json). In a copy, set `instance_sha256` to the SHA-256 of the selected instance file’s raw bytes. Fill in the fields below under `decisions`, remove the top-level `template` marker, and save the file as `my_solution.json`.

Decision fields are `instance_id`, `objective_value`, `wholesale_menu`, `quantities`, `lambda_value`, `response_arguments`.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 生产商批发定价与零售商金融对冲采购决策问题

[English](#english) · [简体中文](#chinese)

**P0455** · 金融与商业

跨领域研究：仓储、物流、供应链。

**论文原名：** Supply Contracts with Financial Hedging

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

生产商制定批发价格菜单，零售商结合已观察到的金融信息安排采购与对冲；金融对冲调整采购资金，但仍保留剩余需求风险。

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

生产商在期初承诺一套批发价，采购时按已观察到的证券价格走势定价。零售商资金有限，可以通过自融资交易，把购买力转移到更需要进货的市场状态。最终需求仍有不确定性。生产商预判零售商在不同价格下的订货量，在期望采购支出受预算约束的条件下选择报价，使自身期望经营利润最大。
<!-- benchmark:scenario-summary:end -->

一个采购期内的金融信息沿二叉树逐步揭示，三例的深度分别为 20、20、21。每种最终金融状态可以单独决定批发报价，两方共用采购预算。Gurobi 合并相同条件需求均值求解，随后核对每片叶的解及全局对偶界；可用 `--full-matrix` 显式建立逐叶 MIQCP。按 I001、I002、I003 顺序，直接决策变量分别至少有 1,048,576、1,048,576、2,097,152 个。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Caldentey, René; Haugh, Martin B. (2009). Supply Contracts with Financial Hedging. Operations Research, 57(1), 47–65. [DOI: 10.1287/opre.1080.0521](https://doi.org/10.1287/opre.1080.0521)

```bibtex
@article{P0455,
  author = {Caldentey, René and Haugh, Martin B.},
  title = {{Supply Contracts with Financial Hedging}},
  journal = {Operations Research},
  year = {2009},
  volume = {57},
  number = {1},
  pages = {47--65},
  doi = {10.1287/opre.1080.0521},
  url = {https://doi.org/10.1287/opre.1080.0521}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1080.0521) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1080.0521) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.1080.0521) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 193 × 129, 193 × 129, 193 × 129（含二次及 MAX 约束的对冲模型）。

样例固定采购时点，以完备金融树描述证券价格历史。各状态共用一个预算乘子，逐节点持仓须从零初始财富复制期末对冲收益。可行报价的利润达到对偶上界时，可确认全局最优。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。使用 Gurobi 求解需要有效许可证。

```shell
python -m pip install gurobipy
```

生成器将分级实例写入新目录 `new_inputs`。求解和检查示例使用随附的小规模实例 I001。

```shell
python generator.py --out new_inputs
python solver_code/solver.py --instance data_instances/small/I001/instance.json --output my_solution.json
python solver_code/check_feasibility.py --instance-file data_instances/small/I001/instance.json --solution my_solution.json
```

[求解器源码](solver_code/source/05_solver.py) · [实例生成器源码](solver_code/source/04_instance_generator.py) · [数学校验器](solver_code/source/publication_check.py) · [来源清单](solver_code/source_manifest.json)

<!-- benchmark:standard-submission:start -->
## 标准提交

本题的 10 个实例共用 [solution_template.json](solution_template.json)。复制模板，将所选实例文件原始字节的 SHA-256 填入 `instance_sha256`，在 `decisions` 中填写以下字段，删除顶层 `template` 标记，另存为 `my_solution.json`。

决策字段为 `instance_id`、`objective_value`、`wholesale_menu`、`quantities`、`lambda_value`、`response_arguments`。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
