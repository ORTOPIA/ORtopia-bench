<a name="english"></a>

# Planning HIV Screening, Testing, and Care Resources in a Health System

[English](#english) · [简体中文](#chinese)

**P0172** · Healthcare

**Source paper:** Planning for HIV Screening, Testing, and Care at the Veterans Health Administration

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0172 mathematical model, page 1 of 2](assets/mathematical_model/page-01.svg)

![P0172 mathematical model, page 2 of 2](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

The three large cases use a coupled extension. The original two risk groups, 14 health states, three service centers and two-year budgets remain in the model. Registered outpatient panels share one workforce across eight hourly sessions on each of 21 working days per month. Each panel receives its original share of primary-care referrals. The cases have 512, 514 and 516 panels per risk group. The original patient-flow and staffing solve is followed by a booking LP that exchanges appointments across pairs of panels and sessions. A submission may specify the full booking distribution for every panel.

A veterans’ health system plans HIV screening, test-result delivery, monitoring, and treatment over several years, together with staffing in primary care, laboratories, and specialty care. Health states and service queues evolve monthly for different risk groups, while long-term staffing remains fixed. Annual budgets are enforced separately, and workloads must fit each location’s staffing capacity. Using the specified approximate planning assessment, the system coordinates screening and care resources to improve cumulative quality-of-life benefit over the horizon.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Deo, Sarang; Rajaram, Kumar; Rath, Sandeep; Karmarkar, Uday S.; Goetz, Matthew B. (2015). Planning for HIV Screening, Testing, and Care at the Veterans Health Administration. Operations Research, 63(2), 287–304. [DOI: 10.1287/opre.2015.1353](https://doi.org/10.1287/opre.2015.1353)

```bibtex
@article{P0172,
  author = {Deo, Sarang and Rajaram, Kumar and Rath, Sandeep and Karmarkar, Uday S. and Goetz, Matthew B.},
  title = {{Planning for HIV Screening, Testing, and Care at the Veterans Health Administration}},
  journal = {Operations Research},
  year = {2015},
  volume = {63},
  number = {2},
  pages = {287--304},
  doi = {10.1287/opre.2015.1353},
  url = {https://doi.org/10.1287/opre.2015.1353}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/opre.2015.1353) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/opre.2015.1353)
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

# 筛查、检测与照护资源规划

[English](#english) · [简体中文](#chinese)

**P0172** · 医疗

**论文原名：** Planning for HIV Screening, Testing, and Care at the Veterans Health Administration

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

三个大实例使用业务耦合扩展模型。原题保留两类风险人群、14 个健康状态、三个服务环节和两年预算。扩展按参保登记组安排门诊预约，每月 21 个工作日、每日 8 个服务时段，两类人群使用同一组员工。每个登记组的预约总量等于原模型分给该组的门诊量。三个实例的每类登记组分别为 512、514、516 个。求解器先按原方法求患者流和人员配置，再用线性规划调整两个登记组在两个时段之间的预约。提交可以为每个登记组指定完整的时段分布。

退伍军人医疗系统需要为未来多年安排艾滋病病毒筛查、检测结果返回、后续监测和治疗，并配置基层医疗、实验室与专科人员。不同风险人群的健康状况和服务等待队列会随月份变化，长期人员配置则保持固定。每年经费必须分别满足预算，各地点的服务量也受人员能力限制。规划依据给定的近似评估方式协调筛查与照护资源，提高整个期间的累计生命质量收益。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Deo, Sarang; Rajaram, Kumar; Rath, Sandeep; Karmarkar, Uday S.; Goetz, Matthew B. (2015). Planning for HIV Screening, Testing, and Care at the Veterans Health Administration. Operations Research, 63(2), 287–304. [DOI: 10.1287/opre.2015.1353](https://doi.org/10.1287/opre.2015.1353)

```bibtex
@article{P0172,
  author = {Deo, Sarang and Rajaram, Kumar and Rath, Sandeep and Karmarkar, Uday S. and Goetz, Matthew B.},
  title = {{Planning for HIV Screening, Testing, and Care at the Veterans Health Administration}},
  journal = {Operations Research},
  year = {2015},
  volume = {63},
  number = {2},
  pages = {287--304},
  doi = {10.1287/opre.2015.1353},
  url = {https://doi.org/10.1287/opre.2015.1353}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/opre.2015.1353) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/opre.2015.1353)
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
