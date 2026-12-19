<a name="english"></a>

# Cloud Capacity Expansion and Cluster Placement under Uncertain Demand

[English](#english) · [简体中文](#chinese)

**P0058** · Information and Quantum Technology

**Source paper:** Efficient Cloud Server Deployment Under Demand Uncertainty

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0058 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0058 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A cloud provider plans rack expansion and chooses suppliers, data centers, and installation dates for existing cluster requests and uncertain future requests. Expansion and decisions for known requests are made in advance, while new requests can be accommodated after demand becomes clear. Rack space, supplier inventories, compatibility, and daily installation capacity limit the choices. The provider balances construction, transportation, installation timing, and unserved-request costs, with particular attention to demand scenarios that could become especially expensive.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Liu, Rui Peng; Mellou, Konstantina; Gong, Evelyn Xiao-Yue; Li, Beibin; Coffee, Thomas; Pathuri, Jeevan; Simchi-Levi, David; Menache, Ishai. (2025). Efficient Cloud Server Deployment Under Demand Uncertainty. Manufacturing & Service Operations Management, 27(2), 425–440. [DOI: 10.1287/msom.2023.0372](https://doi.org/10.1287/msom.2023.0372)

```bibtex
@article{P0058,
  author = {Liu, Rui Peng and Mellou, Konstantina and Gong, Evelyn Xiao-Yue and Li, Beibin and Coffee, Thomas and Pathuri, Jeevan and Simchi-Levi, David and Menache, Ishai},
  title = {{Efficient Cloud Server Deployment Under Demand Uncertainty}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {2},
  pages = {425--440},
  doi = {10.1287/msom.2023.0372},
  url = {https://doi.org/10.1287/msom.2023.0372}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2023.0372) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2023.0372)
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

# 云服务器扩建与分阶段部署

[English](#english) · [简体中文](#chinese)

**P0058** · 信息与量子技术

**论文原名：** Efficient Cloud Server Deployment Under Demand Uncertainty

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

云服务商需要在多个数据中心扩建机架，并为已知和未来可能出现的集群请求安排设备供应、安装地点与日期。扩建和已知请求的安排需提前确定，新增请求则可在需求明确后调整。方案受到机架容量、供应商库存、设备兼容性和每日安装能力限制。服务商希望兼顾扩建、运输、提前或延期安装及未满足请求的费用，并控制高费用需求情景带来的风险。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Liu, Rui Peng; Mellou, Konstantina; Gong, Evelyn Xiao-Yue; Li, Beibin; Coffee, Thomas; Pathuri, Jeevan; Simchi-Levi, David; Menache, Ishai. (2025). Efficient Cloud Server Deployment Under Demand Uncertainty. Manufacturing & Service Operations Management, 27(2), 425–440. [DOI: 10.1287/msom.2023.0372](https://doi.org/10.1287/msom.2023.0372)

```bibtex
@article{P0058,
  author = {Liu, Rui Peng and Mellou, Konstantina and Gong, Evelyn Xiao-Yue and Li, Beibin and Coffee, Thomas and Pathuri, Jeevan and Simchi-Levi, David and Menache, Ishai},
  title = {{Efficient Cloud Server Deployment Under Demand Uncertainty}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2025},
  volume = {27},
  number = {2},
  pages = {425--440},
  doi = {10.1287/msom.2023.0372},
  url = {https://doi.org/10.1287/msom.2023.0372}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2023.0372) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2023.0372)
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
