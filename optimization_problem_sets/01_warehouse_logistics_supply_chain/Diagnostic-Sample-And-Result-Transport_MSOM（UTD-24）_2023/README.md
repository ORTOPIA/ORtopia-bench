<a name="english"></a>

# Daily Transport and Processing of Diagnostic Samples and Results

[English](#english) · [简体中文](#chinese)

**P0008** · Warehousing, Logistics and Supply Chains

**Source paper:** Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0008 mathematical model, page 1 of 3](assets/mathematical_model_en/page-01.svg)

![P0008 mathematical model, page 2 of 3](assets/mathematical_model_en/page-02.svg)

![P0008 mathematical model, page 3 of 3](assets/mathematical_model_en/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A health-service manager plans daily courier routes to move diagnostic samples from health facilities through a district hub to a laboratory and return the results. Courier availability, route stops, mileage limits, and travel budgets restrict the routes, and laboratory trips must pass through the hub. Samples and results also wait for registration and testing, while visits transport only stock ready from the previous day. Using known arrivals and processing calendars, the manager aims to reduce accumulated waiting throughout the process and unfinished work remaining at the planning horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Gibson, Emma; Deo, Sarang; Jónasson, Jónas Oddur; Kachule, Mphatso; Palamountain, Kara. (2023). Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization. Manufacturing & Service Operations Management, 25(4), 1209–1226. [DOI: 10.1287/msom.2022.1182](https://doi.org/10.1287/msom.2022.1182)

```bibtex
@article{P0008,
  author = {Gibson, Emma and Deo, Sarang and J{\'{o}}nasson, J{\'{o}}nas Oddur and Kachule, Mphatso and Palamountain, Kara},
  title = {{Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2023},
  volume = {25},
  number = {4},
  pages = {1209--1226},
  doi = {10.1287/msom.2022.1182},
  url = {https://doi.org/10.1287/msom.2022.1182}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/msom.2022.1182) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/msom.2022.1182)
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

# 诊断样本与检测结果的每日运输和处理安排

[English](#english) · [简体中文](#chinese)

**P0008** · 仓储、物流、供应链

**论文原名：** Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0008 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0008 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

卫生服务管理方要安排每天的取送路线，把各卫生机构的诊断样本经区级枢纽送往实验室，再把检测结果送回来源机构。路线受到配送员人数、停靠次数、行驶里程和阶段预算限制，实验室与普通机构之间不能直接运输。样本和结果还要经历登记、检测等处理环节，当天访问只能运走此前已备妥的批次。管理方结合已知到达量和处理日历，减少整个流程中的等待积压与期末未完成量。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Gibson, Emma; Deo, Sarang; Jónasson, Jónas Oddur; Kachule, Mphatso; Palamountain, Kara. (2023). Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization. Manufacturing & Service Operations Management, 25(4), 1209–1226. [DOI: 10.1287/msom.2022.1182](https://doi.org/10.1287/msom.2022.1182)

```bibtex
@article{P0008,
  author = {Gibson, Emma and Deo, Sarang and J{\'{o}}nasson, J{\'{o}}nas Oddur and Kachule, Mphatso and Palamountain, Kara},
  title = {{Redesigning Sample Transportation in Malawi Through Improved Data Sharing and Daily Route Optimization}},
  journal = {Manufacturing \& Service Operations Management},
  year = {2023},
  volume = {25},
  number = {4},
  pages = {1209--1226},
  doi = {10.1287/msom.2022.1182},
  url = {https://doi.org/10.1287/msom.2022.1182}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/msom.2022.1182) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/msom.2022.1182)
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
