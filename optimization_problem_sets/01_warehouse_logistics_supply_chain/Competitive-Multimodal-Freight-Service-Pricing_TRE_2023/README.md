<a name="english"></a>

# Multimodal Freight Frequencies, Prices and Shipper Choices

[English](#english) · [简体中文](#chinese)

**P0028** · Warehousing, Logistics and Supply Chains

Finance and Business. Set freight-service prices and evaluate shippers’ choices.

**Source paper:** Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0028 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0028 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A multimodal freight operator chooses monthly departure frequencies and prices the transport paths offered to shippers. Shipper classes value time and reliability differently and may use a competitor or decline service. Frequencies determine capacity and waiting on non-truck links, selected paths must meet delivery deadlines, and shipment volumes cannot exceed available capacity. Demand may be split among eligible choices. The operator coordinates prices, frequencies, and freight allocation to maximize net profit after transport, departure, waiting, and unused-capacity costs.
<!-- benchmark:scenario-summary:end -->


The large cases contain 580,000, 580,001 and 580,002 bookings sharing one monthly sea, rail and road network with common frequencies and capacities. Sixteen shipment classes have 28 deadline-feasible route options. The carrier can quote each eligible booking–route pair individually, giving 1,015,000, 1,015,002 and 1,015,004 prices. Gurobi optimizes the original class quantities and service frequencies. Shipment quantities lift the solution to individual bookings, and the checker evaluates their original constraints. Alternative solutions exercise both external delivery of every booking and actual carrier sales on each route class.

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Zhenjie; Zhang, Dezhi; Tavasszy, Lóránt; Fazi, Stefano. (2023). Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes. Transportation Research Part E: Logistics and Transportation Review, 179, Article 103290. [DOI: 10.1016/j.tre.2023.103290](https://doi.org/10.1016/j.tre.2023.103290)

```bibtex
@article{P0028,
  author = {Wang, Zhenjie and Zhang, Dezhi and Tavasszy, L{\'{o}}r{\'{a}}nt and Fazi, Stefano},
  title = {{Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {179},
  pages = {103290},
  doi = {10.1016/j.tre.2023.103290},
  url = {https://doi.org/10.1016/j.tre.2023.103290}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103290) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103290)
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

# 多式联运班次定价与货主服务选择

[English](#english) · [简体中文](#chinese)

**P0028** · 仓储、物流、供应链

金融与商业。为货运服务定价并评估货主的选择。

**论文原名：** Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes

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

多式联运运营商要决定各运输环节的月度班次，并为货主可选择的运输路径定价。不同货主对时间和可靠性的重视程度不同，也可能转向竞争者或不购买服务。班次决定运输能力与非公路环节的等候时间，实际选择的路径必须满足交付期限，承运量不能超过能力。运营商需要把价格、服务频率和货物流向一起考虑，在扣除运输、开班、等待及闲置能力费用后提高净利润。
<!-- benchmark:scenario-summary:end -->


三个大实例分别含 580,000、580,001、580,002 笔货运订舱，共用一个月度海铁公路网络、班次和运能。16 类货物合计有 28 条满足时限的路径，承运人可对每笔货单的每条可行路径单独报价，共有 1,015,000、1,015,002、1,015,004 个可选报价。Gurobi 联合优化班次和各货类运输量，再按每笔货量恢复解并逐单核对。替代解覆盖外部运输商获得全部货单和本承运人在每一类路径上实际成交两种情形。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Zhenjie; Zhang, Dezhi; Tavasszy, Lóránt; Fazi, Stefano. (2023). Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes. Transportation Research Part E: Logistics and Transportation Review, 179, Article 103290. [DOI: 10.1016/j.tre.2023.103290](https://doi.org/10.1016/j.tre.2023.103290)

```bibtex
@article{P0028,
  author = {Wang, Zhenjie and Zhang, Dezhi and Tavasszy, L{\'{o}}r{\'{a}}nt and Fazi, Stefano},
  title = {{Integrated multimodal freight service network design and pricing with a competing service integrator and heterogeneous shipper classes}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {179},
  pages = {103290},
  doi = {10.1016/j.tre.2023.103290},
  url = {https://doi.org/10.1016/j.tre.2023.103290}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103290) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103290)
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
