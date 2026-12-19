<a name="english"></a>

# Robust Portfolio Selection from Paired Historical Information

[English](#english) · [简体中文](#chinese)

**P0074** · Finance and Business

**Source paper:** Robustifying Conditional Portfolio Decisions via Optimal Transport

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0074 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An investment manager uses current market information and paired historical observations of market conditions and asset returns to choose a suitable portfolio. Allowable ranges for allocations and the auxiliary return assessment are specified in advance. The assessment accounts for differences between present conditions and past observations, together with the required tradeoff involving returns. Within these investment requirements, the manager seeks an allocation with a low risk assessment that remains robust to the allowed shifts in historical data.
<!-- benchmark:scenario-summary:end -->

[Recomputation record for large instance I012](validation/2026-11-19-p0074-i012.md)

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Nguyen, Viet Anh; Zhang, Fan; Wang, Shanshan; Blanchet, José; Delage, Erick; Ye, Yinyu. (2025). Robustifying Conditional Portfolio Decisions via Optimal Transport. Operations Research, 73(5), 2801–2829. [DOI: 10.1287/opre.2021.0243](https://doi.org/10.1287/opre.2021.0243)

```bibtex
@article{P0074,
  author = {Nguyen, Viet Anh and Zhang, Fan and Wang, Shanshan and Blanchet, Jos{\'{e}} and Delage, Erick and Ye, Yinyu},
  title = {{Robustifying Conditional Portfolio Decisions via Optimal Transport}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {5},
  pages = {2801--2829},
  doi = {10.1287/opre.2021.0243},
  url = {https://doi.org/10.1287/opre.2021.0243}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2021.0243) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2021.0243)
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

The three large instances contain 1,000,000, 1,000,001 and 1,000,002 tradable securities, respectively, plus one prohibited security each. Every security has a distinct identifier and eight observed returns, and all securities share one investment budget. Each tradable security has a nonnegative portfolio weight that rules out short selling. Use `--size` for the number of paired market observations and `--assets` for the total number of securities, including the prohibited security.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 利用历史配对信息选择稳健投资组合

[English](#english) · [简体中文](#chinese)

**P0074** · 金融与商业

**论文原名：** Robustifying Conditional Portfolio Decisions via Optimal Transport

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

投资经理需要根据当前市场辅助信息和历史资产收益，选择适合当前条件的投资组合。每条历史记录中的市场信息与对应收益保持配对，投资配置及相关收益评估的允许范围事先规定。方案考虑当前条件与历史观察的差异，并结合收益权衡评估潜在风险。经理希望在这些投资要求下，找到对历史样本偏移更稳健、风险评价尽可能低的配置。
<!-- benchmark:scenario-summary:end -->

[大规模实例 I012 的复算记录](validation/2026-11-19-p0074-i012.md)

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Nguyen, Viet Anh; Zhang, Fan; Wang, Shanshan; Blanchet, José; Delage, Erick; Ye, Yinyu. (2025). Robustifying Conditional Portfolio Decisions via Optimal Transport. Operations Research, 73(5), 2801–2829. [DOI: 10.1287/opre.2021.0243](https://doi.org/10.1287/opre.2021.0243)

```bibtex
@article{P0074,
  author = {Nguyen, Viet Anh and Zhang, Fan and Wang, Shanshan and Blanchet, Jos{\'{e}} and Delage, Erick and Ye, Yinyu},
  title = {{Robustifying Conditional Portfolio Decisions via Optimal Transport}},
  journal = {Operations Research},
  year = {2025},
  volume = {73},
  number = {5},
  pages = {2801--2829},
  doi = {10.1287/opre.2021.0243},
  url = {https://doi.org/10.1287/opre.2021.0243}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2021.0243) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2021.0243)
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

三个大实例分别包含 1,000,000、1,000,001 和 1,000,002 只可投资证券，各另有一只禁投证券。每只证券都有独立标识和八期历史收益，所有证券共同分配同一笔资金。每只可投资证券的非负权重约束防止卖空。运行生成器时，`--size` 指定成对的市场观测数，`--assets` 指定含禁投证券在内的证券总数。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
