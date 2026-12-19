<a name="english"></a>

# Learning Short Classification Rules from Observed Features

[English](#english) · [简体中文](#chinese)

**P0099** · Information and Quantum Technology

**Source paper:** Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0099 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

An analyst seeks short, interpretable feature rules from observations with positive and negative labels. Each rule selects conditions indicating whether particular features are present, subject to a fixed number of rules and a limit on features per rule. Acceptance and classification records for the two classes follow the specified requirements, and observation weights express their importance. Empty rules remain permitted. The objective is to maximize the total weight of correctly recorded classifications while keeping the selected rules compact.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Balvert, Marleen. (2024). Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets. INFORMS Journal on Computing, 36(3), 723–741. [DOI: 10.1287/ijoc.2021.0284](https://doi.org/10.1287/ijoc.2021.0284)

```bibtex
@article{P0099,
  author = {Balvert, Marleen},
  title = {{Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {3},
  pages = {723--741},
  doi = {10.1287/ijoc.2021.0284},
  url = {https://doi.org/10.1287/ijoc.2021.0284}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2021.0284) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2021.0284)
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

Each large instance uses 96 distinct training observations with 1,000,003, 1,000,004 or 1,000,005 binary features. Every feature has a distinct measured signature across the training set. The classifier combines two conjunctions, each using at most two features, and maximizes weighted correct classifications. Use `--size` for the observation count and `--features` for the predictor count.


<!-- benchmark:standard-submission:start -->
Standard submission: all ten instances of this problem share [solution_template.json](solution_template.json) in the problem directory. In a copy, enter the SHA-256 of the selected instance file and your own decisions. Remove the top-level `template` marker and save as `my_solution.json`. See [filling the template and checking feasibility](../../../docs/SUBMISSIONS.en.md).
<!-- benchmark:standard-submission:end -->

---

<a name="chinese"></a>

# 从有无特征中选择简短分类规则

[English](#english) · [简体中文](#chinese)

**P0099** · 信息与量子技术

**论文原名：** Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets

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

数据分析人员希望从带有正负标签的观测中选出简短、易理解的特征规则。每条规则挑选若干表示特征是否出现的条件，规则总数和单条规则可用特征数事先限定。正负样本的接纳与分类记录分别遵守给定要求，观测的重要性由权重体现，空规则也在允许范围内。目标是提高正确分类记录的总权重，同时保持所选择规则的简洁性。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Balvert, Marleen. (2024). Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets. INFORMS Journal on Computing, 36(3), 723–741. [DOI: 10.1287/ijoc.2021.0284](https://doi.org/10.1287/ijoc.2021.0284)

```bibtex
@article{P0099,
  author = {Balvert, Marleen},
  title = {{Iterative Rule Extension for Logic Analysis of Data: An MILP-Based Heuristic to Derive Interpretable Binary Classifiers from Large Data Sets}},
  journal = {INFORMS Journal on Computing},
  year = {2024},
  volume = {36},
  number = {3},
  pages = {723--741},
  doi = {10.1287/ijoc.2021.0284},
  url = {https://doi.org/10.1287/ijoc.2021.0284}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2021.0284) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2021.0284)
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

三个大实例均使用 96 条不同的训练观测，分别记录 1,000,003、1,000,004 和 1,000,005 个二元特征。每个特征在训练集上的取值向量都不同。分类器由两个合取规则组成，每个规则最多选择两个特征，目标是最大化加权分类正确数。运行生成器时，`--size` 指定训练观测数，`--features` 指定二元特征数。


<!-- benchmark:standard-submission:start -->
标准解提交：本题的 10 个实例共用题目根目录的 [solution_template.json](solution_template.json)。在模板副本中填写当前实例文件的 SHA-256 和自己求出的决策，删除顶层 `template` 标记，另存为 `my_solution.json`。详见[模板填写与可行性检查](../../../docs/SUBMISSIONS.md)。
<!-- benchmark:standard-submission:end -->
