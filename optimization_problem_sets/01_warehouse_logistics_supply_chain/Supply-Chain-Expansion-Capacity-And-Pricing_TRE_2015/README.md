<a name="english"></a>

# Facilities, capacity, pricing and finance in a multi-period supply chain

[English](#english) · [简体中文](#chinese)

**P0184** · Warehousing, Logistics and Supply Chains

Industrial Production and Scheduling. Choose production-capacity installation and expansion in each period.
Finance and Business. Choose product price levels in each period while coordinating investment budgets and funds carried forward.

**Source paper:** Dynamic supply chain network design with capacity planning and multi-period pricing

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0184 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0184 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0184 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A company plans factories, warehouses, production capacity, product prices, and material flows over several periods. Price levels determine regional demand, while shortages reduce sales revenue and incur penalties. Opened facilities remain in operation, and production, transportation, storage, and handling capacities are limited. Capital investments must fit period budgets and available carried-forward funds. The company coordinates network expansion, pricing, and daily operations to maximize operating net income together with the value of funds remaining at the horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Fattahi, Mohammad; Mahootchi, Masoud; Govindan, Kannan; Moattar Husseini, Seyed Mohammad. (2015). Dynamic supply chain network design with capacity planning and multi-period pricing. Transportation Research Part E: Logistics and Transportation Review, 81, 169–202. [DOI: 10.1016/j.tre.2015.06.007](https://doi.org/10.1016/j.tre.2015.06.007)

```bibtex
@article{P0184,
  author = {Fattahi, Mohammad and Mahootchi, Masoud and Govindan, Kannan and Moattar Husseini, Seyed Mohammad},
  title = {{Dynamic supply chain network design with capacity planning and multi-period pricing}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2015},
  volume = {81},
  pages = {169--202},
  doi = {10.1016/j.tre.2015.06.007},
  url = {https://doi.org/10.1016/j.tre.2015.06.007}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2015.06.007) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2015.06.007)
<!-- benchmark:paper-citation:end -->

| File or directory | Contents |
| --- | --- |
| [paper.pdf](paper.pdf) | Source paper |
| [mathematical_model.tex](mathematical_model.tex) | Mathematical model |
| [generator.py](generator.py) | Single-file instance generation, solving and feasibility validation |
| [data_instances](data_instances/README.md) | Three small, four medium and three large instances with corresponding results |
| [problem_description/with_symbols](problem_description/with_symbols) | Symbolic descriptions in Chinese and English |
| [problem_description/without_symbols](problem_description/without_symbols) | Plain-language descriptions in Chinese and English |
| [solver_code](solver_code) | Solvers and feasibility checking |

`generator.py` contains the instance construction, solver and feasibility validation code together with the required base data, and runs as a standalone file. Run `python generator.py --help` for scale, seed and output options. Install the third-party libraries used by the problem and configure a license for models using Gurobi.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 多周期供应链的设施、产能、定价与资金安排

[English](#english) · [简体中文](#chinese)

**P0184** · 仓储、物流、供应链

工业生产、作业调度。决定各期生产能力的安装与扩充。
金融与商业。逐期选择产品价格水平，并协调投资预算和资金结转。

**论文原名：** Dynamic supply chain network design with capacity planning and multi-period pricing

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 3 页](assets/mathematical_model_zh/page-01.svg)

![数学模型，第 2 页，共 3 页](assets/mathematical_model_zh/page-02.svg)

![数学模型，第 3 页，共 3 页](assets/mathematical_model_zh/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

企业需要在多个周期内建设和运营工厂、仓库，配置生产能力，并决定产品价格、生产运输与库存。价格等级影响各客户地区的需求，未满足需求会损失收入并产生缺货费用。已开设施持续运营，生产、运输、仓储和处理能力均有限，建设投资还受到各期预算与资金结转约束。企业希望把网络扩张、定价和日常运营结合起来，提高经营净收入及期末资金价值。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Fattahi, Mohammad; Mahootchi, Masoud; Govindan, Kannan; Moattar Husseini, Seyed Mohammad. (2015). Dynamic supply chain network design with capacity planning and multi-period pricing. Transportation Research Part E: Logistics and Transportation Review, 81, 169–202. [DOI: 10.1016/j.tre.2015.06.007](https://doi.org/10.1016/j.tre.2015.06.007)

```bibtex
@article{P0184,
  author = {Fattahi, Mohammad and Mahootchi, Masoud and Govindan, Kannan and Moattar Husseini, Seyed Mohammad},
  title = {{Dynamic supply chain network design with capacity planning and multi-period pricing}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2015},
  volume = {81},
  pages = {169--202},
  doi = {10.1016/j.tre.2015.06.007},
  url = {https://doi.org/10.1016/j.tre.2015.06.007}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2015.06.007) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2015.06.007)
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
