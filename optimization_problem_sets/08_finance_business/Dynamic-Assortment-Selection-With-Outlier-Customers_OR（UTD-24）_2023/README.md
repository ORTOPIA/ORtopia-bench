<a name="english"></a>

# Retailer Product Assortment Selection and Customer Offer Planning Problem

[English](#english) · [简体中文](#chinese)

**P0469** · Finance and Business

**Source paper:** Robust Dynamic Assortment Optimization in the Presence of Outlier Customers

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)

The retailer selects an assortment within the display capacity and updates it using purchase and no-purchase observations. Customer types are unobserved, and cumulative regret is evaluated under typical-customer preferences.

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

In each round a retailer displays a limited assortment of substitutable items. A customer can purchase one displayed item or leave without buying. The retailer knows item revenues and learns about typical preferences from past displays and choices, while outlier customers remain unidentified. It chooses assortments to minimize the cumulative revenue gap from the best assortment for typical customers, evaluating even the rounds with outliers under the typical choice law.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Chen, Xi; Krishnamurthy, Akshay; Wang, Yining. (2024). Robust Dynamic Assortment Optimization in the Presence of Outlier Customers. Operations Research, 72(3), 999–1015. [DOI: 10.1287/opre.2020.0281](https://doi.org/10.1287/opre.2020.0281)

```bibtex
@article{P0469,
  author = {Chen, Xi and Krishnamurthy, Akshay and Wang, Yining},
  title = {{Robust Dynamic Assortment Optimization in the Presence of Outlier Customers}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {3},
  pages = {999--1015},
  doi = {10.1287/opre.2020.0281},
  url = {https://doi.org/10.1287/opre.2020.0281}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2020.0281) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2020.0281) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/opre.2020.0281) · [Paper PDF](paper.pdf)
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

Small instances I001, I002 and I003 contain 27,568 × 1,723, 75,306 × 3,423, 178,727 × 6,163 variables × constraints, respectively (sequential policy model over all reachable offer and purchase histories).

The three large instances have two products, one slot and ten arrivals, with distinct prices and utilities. Each full history tree has 7,324,218 variables and 2,441,406 flow conservation equations. HiGHS solves the LP and the independent checker verifies the public assortment policy.


Each small instance covers three customer arrivals, two available slots, and five, six or seven products. One arrival may be an outlier. Every feasible offer and purchase history belongs to a single sequence-form model. SciPy HiGHS solves its full-support, uncontaminated MNL objective. The public policy attains zero regret under every permitted contamination by the utility-box certificate.

In all ten instances, filling the assortment with the highest public-revenue items is optimal throughout the specified range of typical utilities. Offering that fixed assortment every round therefore gives zero regret. Hidden utilities are available only to the evaluator.

[Detailed model and notation](problem_description/model_details.md) · [Symbolic problem statement](problem_description/with_symbols/problem_statement_symbolic.md) · [Plain-language statement](problem_description/without_symbols/problem_statement_plain.md) · [Ten inputs and solver results](data_instances/README.md)

## Generate, solve and check

Run the commands from this problem directory.

```shell
python -m pip install numpy scipy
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

Decision fields are `offers_all_periods_zero_based`.

- `offers_all_periods_zero_based` — List of zero-based item indices offered in every period.

A compact submission lists a constant assortment in zero-based item order. The verifier checks that public revenues determine it within capacity, that it maximizes typical revenue throughout the certified utility range, and that zero TOTE regret is attained. A general history-dependent policy requires its own evaluation.

Use the checker above, or run `tools/check_added_problems.py` from the repository root. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 零售商商品组合选择与顾客展示安排问题

[English](#english) · [简体中文](#chinese)

**P0469** · 金融与商业

**论文原名：** Robust Dynamic Assortment Optimization in the Presence of Outlier Customers

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)

零售商从候选商品中选出容量允许的展示组合，再根据购买和放弃购买的记录调整选品。顾客类型无法预先辨认，累计遗憾按典型顾客的收益衡量。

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

零售商每轮从一组可相互替代的商品中挑选有限数量展示，顾客可以购买其中一件或不买。零售商知道单件收益，并通过以往的展示与购买记录了解普通顾客的偏好，但无法识别行为异常的顾客。零售商选择各轮商品组合，力求缩小相对于普通顾客最优组合的累计期望收益差距，异常顾客到达的轮次也按普通顾客的选择规律计入。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chen, Xi; Krishnamurthy, Akshay; Wang, Yining. (2024). Robust Dynamic Assortment Optimization in the Presence of Outlier Customers. Operations Research, 72(3), 999–1015. [DOI: 10.1287/opre.2020.0281](https://doi.org/10.1287/opre.2020.0281)

```bibtex
@article{P0469,
  author = {Chen, Xi and Krishnamurthy, Akshay and Wang, Yining},
  title = {{Robust Dynamic Assortment Optimization in the Presence of Outlier Customers}},
  journal = {Operations Research},
  year = {2024},
  volume = {72},
  number = {3},
  pages = {999--1015},
  doi = {10.1287/opre.2020.0281},
  url = {https://doi.org/10.1287/opre.2020.0281}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2020.0281) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2020.0281) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/opre.2020.0281) · [论文 PDF](paper.pdf)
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

按 I001、I002、I003 的顺序，三个小实例的变量数 × 约束数分别为 27,568 × 1,723, 75,306 × 3,423, 178,727 × 6,163（包含每个可达销售历史的时序策略模型）。

三个大实例各有两种商品、一个陈列位和十次到达，价格和需求效用随实例变化。完整历史树均有 7,324,218 个变量、2,441,406 条流守恒约束；HiGHS 求解后，公开选品策略通过独立校验。


三个小例均有三次顾客到达、两个陈列名额，分别提供五种、六种或七种商品，一次到达可以是异常顾客。所有可行的报价和购买历史共同组成一个序列形式模型。SciPy HiGHS 求解无污染、全支撑的 MNL 目标；效用区间证明验证同一公开策略在所有允许污染下均达到零遗憾。

十个样例中，按公开收益取容量允许的前几种商品，在给定的全部普通顾客效用范围内均为最优。因此每轮展示这个固定组合即可达到零遗憾，隐藏效用仅供核验使用。

[完整模型说明与符号](problem_description/model_details_CN.md) · [有符号题面](problem_description/with_symbols/problem_statement_symbolic_CN.md) · [无符号题面](problem_description/without_symbols/problem_statement_plain_CN.md) · [十个分级实例与求解结果](data_instances/README.md#chinese)

## 生成、求解与检查

在本题目录运行以下命令。

```shell
python -m pip install numpy scipy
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

决策字段为 `offers_all_periods_zero_based`。

在 `offers_all_periods_zero_based` 中列出各期共同提供的商品，编号从 0 开始。

本题校验给定效用范围内的固定选品策略及其零遗憾证明。历史依赖型策略需要另行核验。

可使用上方本题检查器，或从仓库根目录调用 `tools/check_added_problems.py`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
