<a name="english"></a>

# Berths, quay cranes, vessel speeds and shore power

[English](#english) · [简体中文](#chinese)

**P0204** · Aviation, Railways and Maritime Ports

Energy and Infrastructure. Given vessel–berth shore-power compatibility, shipping companies choose hourly shore-power connections by comparing time-of-use electricity charges, alternative fuel costs, and port-fee discounts.

**Source paper:** Berth allocation and quay crane assignment considering the adoption of different green technologies

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0204 mathematical model, page 1 of 4](assets/mathematical_model_en/page-01.svg)

![P0204 mathematical model, page 2 of 4](assets/mathematical_model_en/page-02.svg)

![P0204 mathematical model, page 3 of 4](assets/mathematical_model_en/page-03.svg)

![P0204 mathematical model, page 4 of 4](assets/mathematical_model_en/page-04.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A port and shipping companies coordinate vessel arrivals, berths, cranes, and energy use. The port sets berth assignments, berthing and departure times, and hourly crane allocations. Shipping companies respond by choosing speeds, permitted fuels, and shore-power use that minimize their own operating costs. Vessel dimensions, handling volumes, crane availability, speed limits, and shore-power eligibility constrain the arrangements. Electricity tariffs and port-fee discounts also matter. The port evaluates delay penalties for green-technology vessel groups and the fleet overall while accounting for companies’ cost-minimizing responses.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Yu, Jingjing; Tang, Guolei; Voß, Stefan; Song, Xiangqun. (2023). Berth allocation and quay crane assignment considering the adoption of different green technologies. Transportation Research Part E: Logistics and Transportation Review, 176, Article 103185. [DOI: 10.1016/j.tre.2023.103185](https://doi.org/10.1016/j.tre.2023.103185)

```bibtex
@article{P0204,
  author = {Yu, Jingjing and Tang, Guolei and Vo{\ss}, Stefan and Song, Xiangqun},
  title = {{Berth allocation and quay crane assignment considering the adoption of different green technologies}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {176},
  pages = {103185},
  doi = {10.1016/j.tre.2023.103185},
  url = {https://doi.org/10.1016/j.tre.2023.103185}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103185) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103185)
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

# 泊位岸桥与船舶航速岸电安排

[English](#english) · [简体中文](#chinese)

**P0204** · 民航、铁路与海运港口

能源与基础设施。给定船舶和泊位的岸电兼容性，船公司逐小时选择是否接用岸电，比较分时电费、替代燃油成本和港费折扣。

**论文原名：** Berth allocation and quay crane assignment considering the adoption of different green technologies

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0204 数学模型，第 1 页，共 2 页](assets/mathematical_model/page-01.svg)

![P0204 数学模型，第 2 页，共 2 页](assets/mathematical_model/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

港口与船公司共同协调船舶到港、泊位、岸桥和能源使用。港口安排靠离泊时刻、泊位及逐小时岸桥配置，船公司则根据这些安排选择航速、合法燃料和岸电使用，以降低自身运营费用。方案须符合船长、泊位与岸桥能力、箱量、航速和岸电适用条件，并考虑电价及港费优惠。港口侧关注采用不同绿色技术船舶及全体船舶的延误罚金，需同时考虑船公司的最低费用响应。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Yu, Jingjing; Tang, Guolei; Voß, Stefan; Song, Xiangqun. (2023). Berth allocation and quay crane assignment considering the adoption of different green technologies. Transportation Research Part E: Logistics and Transportation Review, 176, Article 103185. [DOI: 10.1016/j.tre.2023.103185](https://doi.org/10.1016/j.tre.2023.103185)

```bibtex
@article{P0204,
  author = {Yu, Jingjing and Tang, Guolei and Vo{\ss}, Stefan and Song, Xiangqun},
  title = {{Berth allocation and quay crane assignment considering the adoption of different green technologies}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {176},
  pages = {103185},
  doi = {10.1016/j.tre.2023.103185},
  url = {https://doi.org/10.1016/j.tre.2023.103185}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103185) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103185)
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
