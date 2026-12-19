<a name="english"></a>

# Bus Fleet and Fast-Charging Infrastructure Design

[English](#english) · [简体中文](#chinese)

**P0159** · Public Transit and Shared Mobility

Energy and Infrastructure. Plan bus charging infrastructure by choosing charger equipment, quantities, or locations.

**Source paper:** Designing fast-charge urban electric bus services: An Integer Linear Programming model

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model is compiled below from the English LaTeX source. Select a page to enlarge it.

[English LaTeX source](mathematical_model_EN.tex)

![P0159 mathematical model, page 1 of 2](assets/mathematical_model_en/page-01.svg)

![P0159 mathematical model, page 2 of 2](assets/mathematical_model_en/page-02.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A transport authority plans bus electrification together with fast-charging infrastructure. It decides which vehicles to purchase or retain, which charging technologies to use, and where to add charging points, plugs, and power connections. The plan must respect passenger capacity and service-frequency requirements as well as technology compatibility, site limits, power availability, and capital and operating budgets. Its overall assessment rewards electric-bus service while limiting retained conventional capacity and new infrastructure requirements.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Battaïa, Olga; Dolgui, Alexandre; Guschinsky, Nikolai; Kovalyov, Mikhail Y. (2023). Designing fast-charge urban electric bus services: An Integer Linear Programming model. Transportation Research Part E: Logistics and Transportation Review, 171, Article 103065. [DOI: 10.1016/j.tre.2023.103065](https://doi.org/10.1016/j.tre.2023.103065)

```bibtex
@article{P0159,
  author = {Batta{\"{\i}}a, Olga and Dolgui, Alexandre and Guschinsky, Nikolai and Kovalyov, Mikhail Y.},
  title = {{Designing fast-charge urban electric bus services: An Integer Linear Programming model}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {171},
  pages = {103065},
  doi = {10.1016/j.tre.2023.103065},
  url = {https://doi.org/10.1016/j.tre.2023.103065}
}
```

Sources: [DOI / publication](https://doi.org/10.1016/j.tre.2023.103065) · [Crossref DOI metadata](https://api.crossref.org/works/10.1016/j.tre.2023.103065)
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

## Million-variable large instances

Four bus routes share infrastructure budgets and substations. Route three chooses among charging patterns that all include a compulsory site. The three cases have at least 1,048,576, 2,097,152, 4,194,304 direct decision variables, respectively.

```bash
python generator.py --scale large --charging-options --size 20 --seed 20261591 --time-limit 3600 --out generated/I001
```

---

<a name="chinese"></a>

# 公交车队与快速充电设施联合配置

[English](#english) · [简体中文](#chinese)

**P0159** · 公交与共享出行运营

能源与基础设施。配置公交充电设施，选择充电设备、数量或布局。

**论文原名：** Designing fast-charge urban electric bus services: An Integer Linear Programming model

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

交通管理者需要把公交线路的电动化与快速充电设施建设一起规划，决定采购和保留哪些车辆、采用何种充电类型，以及在哪里增加充电点、插头和供电连接。方案既要满足线路载客与发车间隔要求，也受车型兼容、站点空间、供电能力和建设运营预算限制。目标是扩大电动车服务贡献，同时控制传统车辆保留规模和新增基础设施投入。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Battaïa, Olga; Dolgui, Alexandre; Guschinsky, Nikolai; Kovalyov, Mikhail Y. (2023). Designing fast-charge urban electric bus services: An Integer Linear Programming model. Transportation Research Part E: Logistics and Transportation Review, 171, Article 103065. [DOI: 10.1016/j.tre.2023.103065](https://doi.org/10.1016/j.tre.2023.103065)

```bibtex
@article{P0159,
  author = {Batta{\"{\i}}a, Olga and Dolgui, Alexandre and Guschinsky, Nikolai and Kovalyov, Mikhail Y.},
  title = {{Designing fast-charge urban electric bus services: An Integer Linear Programming model}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2023},
  volume = {171},
  pages = {103065},
  doi = {10.1016/j.tre.2023.103065},
  url = {https://doi.org/10.1016/j.tre.2023.103065}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2023.103065) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2023.103065)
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

## 百万变量大实例

四条公交线路共用基建预算和变电站。第三条线路在含必停充电站的不同充电方案中作出选择。 三个大实例分别有至少 1,048,576, 2,097,152, 4,194,304 个直接决策变量。

```bash
python generator.py --scale large --charging-options --size 20 --seed 20261591 --time-limit 3600 --out generated/I001
```
