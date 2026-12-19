<a name="english"></a>

# Single-Product Dynamic Pricing Problem

[English](#english) · [简体中文](#chinese)

**P0466** · Finance and Business

**Source paper:** Regime-Dependent Approximations for the Single-Item Dynamic Pricing Problem

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

A firm adjusts the price of one product over a finite horizon with fixed initial stock.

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

A firm sells a single product from finite stock over a fixed selling horizon. Customers arrive randomly in continuous time and buy at most one unit each. The firm posts its price before learning a customer’s valuation. A low price may exhaust stock early, while a high price may leave units unsold. The firm adjusts its price, or equivalently the purchase probability, to the remaining time and stock to maximize expected revenue.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Abdallah, Tarek; Reed, Josh. (2026). Regime-Dependent Approximations for the Single-Item Dynamic Pricing Problem. Operations Research, 74(3), 1388–1407. [DOI: 10.1287/opre.2025.1656](https://doi.org/10.1287/opre.2025.1656)

```bibtex
@article{P0466,
  author = {Abdallah, Tarek and Reed, Josh},
  title = {{Regime-Dependent Approximations for the Single-Item Dynamic Pricing Problem}},
  journal = {Operations Research},
  year = {2026},
  volume = {74},
  number = {3},
  pages = {1388--1407},
  doi = {10.1287/opre.2025.1656},
  url = {https://doi.org/10.1287/opre.2025.1656}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2025.1656) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2025.1656) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2025.1656) · [Paper PDF](paper.pdf)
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

The instances use bounded uniform valuations and retain continuous-time pricing. The checker certifies the feedback policy through its differential equations and rational bounds at each initial inventory. Other price paths require their own proof that they attain the reported revenue.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory.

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

Decision fields are `policy`, `stock_levels`.

- `policy` — `{"family": "uniform_A115"}`
- `stock_levels` — One row per inventory k with stock and rational lower/upper bounds for value, initial_price, initial_purchase_probability and Pi_at_zero.

The checker verifies a continuous-time uniform-law feedback identified by its differential equations and rational enclosures at each initial inventory. It certifies this feedback representation; alternative path descriptions require their own attainment proof.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

## Million-variable large instances

Each case prices a single item over one selling horizon with Poisson arrivals and exponentially distributed valuations. Each sale depletes stock by one. The original policy assigns a time-dependent quote to every positive inventory level. The first case has 1,000,000 such levels. The solution gives the pricing rule for the whole horizon and the quote at each stock level at the midpoint. The checker verifies those quotes and the expected revenue.

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```

---

<a name="chinese"></a>

# 单一商品动态定价问题

[English](#english) · [简体中文](#chinese)

**P0466** · 金融与商业

**论文原名：** Regime-Dependent Approximations for the Single-Item Dynamic Pricing Problem

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

企业在有限库存与销售期限下调整单一商品的价格。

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

企业在有限销售期内出售一种无法补货的商品。顾客在连续时间中随机到达，每人至多购买一件，企业在定价时还不知道该顾客的估值。价格过低可能提前耗尽库存，价格过高则可能在销售期结束时仍有余货。企业根据剩余库存和剩余时间调整报价，或等价地选择购买概率，使期望销售收入最大。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Abdallah, Tarek; Reed, Josh. (2026). Regime-Dependent Approximations for the Single-Item Dynamic Pricing Problem. Operations Research, 74(3), 1388–1407. [DOI: 10.1287/opre.2025.1656](https://doi.org/10.1287/opre.2025.1656)

```bibtex
@article{P0466,
  author = {Abdallah, Tarek and Reed, Josh},
  title = {{Regime-Dependent Approximations for the Single-Item Dynamic Pricing Problem}},
  journal = {Operations Research},
  year = {2026},
  volume = {74},
  number = {3},
  pages = {1388--1407},
  doi = {10.1287/opre.2025.1656},
  url = {https://doi.org/10.1287/opre.2025.1656}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2025.1656) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2025.1656) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2025.1656) · [论文 PDF](paper.pdf)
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

样例使用有界均匀估值分布，保留连续时间定价。核验通过各初始库存对应的微分方程及有理数上下界确认反馈策略，对其他价格路径需另行证明其达到所报收益。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。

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

决策字段为 `policy`、`stock_levels`。

将 `policy.family` 设为 `uniform_A115`。在 `stock_levels` 中按库存水平逐行填写 `stock` 和四项量的有理数上下界，分别对应价值、初始价格、初始购买概率和零时刻的 Π。

校验器根据均匀估值分布下的微分方程和有理数区间检验各库存水平的反馈策略。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->

## 百万变量大实例

每个大实例是一件商品在一个销售期内的动态定价问题。顾客到达服从泊松过程，估值服从指数分布。每笔销售将剩余库存减一。原模型为每个正库存水平规定随剩余时间变化的报价，首例共有 1,000,000 个正库存水平。解给出完整定价规则及各库存水平在销售期中点的报价。验解器逐项检查报价，并核对期望收益。

```bash
python generator.py --scale large --out generated
python generator.py --solve --instance generated/large/I001/instance.json --time-limit 3600 --output generated/large/I001/solution.json
python generator.py --check --instance generated/large/I001/instance.json --solution generated/large/I001/solution.json
```
