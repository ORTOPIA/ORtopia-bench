<a name="english"></a>

# Generation and forward trading for an electricity producer

[English](#english) · [简体中文](#chinese)

**P0169** · Finance and Business

Energy and Infrastructure. Schedule generator operation and output alongside forward trading.

**Source paper:** A Stochastic Programming Approach to Power Portfolio Optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0169 mathematical model, page 1 of 4](assets/mathematical_model/page-01.svg)

![P0169 mathematical model, page 2 of 4](assets/mathematical_model/page-02.svg)

![P0169 mathematical model, page 3 of 4](assets/mathematical_model/page-03.svg)

![P0169 mathematical model, page 4 of 4](assets/mathematical_model/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An electricity company supplies regulated customers while coordinating its generators, forward and spot electricity trades, and natural-gas purchases under given operating conditions. Planning spans multiple periods and peak or off-peak products. Fuel and electricity balances, generator availability, operating requirements, trading positions, and liquidity limits must hold. The company must also meet periodic profit thresholds and limit losses on specified dates. It seeks to increase total operating profit through an integrated generation, trading, and fuel plan.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Sen, Suvrajeet; Yu, Lihua; Genc, Talat. (2006). A Stochastic Programming Approach to Power Portfolio Optimization. Operations Research, 54(1), 55–72. [DOI: 10.1287/opre.1050.0264](https://doi.org/10.1287/opre.1050.0264)

```bibtex
@article{P0169,
  author = {Sen, Suvrajeet and Yu, Lihua and Genc, Talat},
  title = {{A Stochastic Programming Approach to Power Portfolio Optimization}},
  journal = {Operations Research},
  year = {2006},
  volume = {54},
  number = {1},
  pages = {55--72},
  doi = {10.1287/opre.1050.0264},
  url = {https://doi.org/10.1287/opre.1050.0264}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.1050.0264) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.1050.0264)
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

# 电力企业的发电、远期交易与利润安排

[English](#english) · [简体中文](#chinese)

**P0169** · 金融与商业

能源与基础设施。在远期交易之外安排发电机组运行和出力。

**论文原名：** A Stochastic Programming Approach to Power Portfolio Optimization

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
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

电力企业需要在给定经营条件下，为受监管用户供电，并协调自有机组、电力远期和现货交易以及天然气采购。规划跨越多个周期和峰谷时段，既要维持燃料与电力收支，也要满足机组可用性、运行要求、交易持仓和流动性限制。企业还需达到各周期利润门槛，并控制指定日期的亏损。目标是把发电、购售电和燃料安排结合起来，提高整体经营利润。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Sen, Suvrajeet; Yu, Lihua; Genc, Talat. (2006). A Stochastic Programming Approach to Power Portfolio Optimization. Operations Research, 54(1), 55–72. [DOI: 10.1287/opre.1050.0264](https://doi.org/10.1287/opre.1050.0264)

```bibtex
@article{P0169,
  author = {Sen, Suvrajeet and Yu, Lihua and Genc, Talat},
  title = {{A Stochastic Programming Approach to Power Portfolio Optimization}},
  journal = {Operations Research},
  year = {2006},
  volume = {54},
  number = {1},
  pages = {55--72},
  doi = {10.1287/opre.1050.0264},
  url = {https://doi.org/10.1287/opre.1050.0264}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.1050.0264) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.1050.0264)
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
