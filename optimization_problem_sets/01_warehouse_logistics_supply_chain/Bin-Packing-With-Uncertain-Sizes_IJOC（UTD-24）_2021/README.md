<a name="english"></a>

# Opening Containers and Assigning Items with Uncertain Sizes

[English](#english) · [简体中文](#chinese)

**P0029** · Warehousing, Logistics and Supply Chains

**Source paper:** Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning

<!-- scenario-figure:start -->
## Scenario

![Problem scenario illustration](assets/scene_en.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## Mathematical model

The complete model below is compiled from the original LaTeX source, including its notation, objective, and constraints. Select a page to view it at full size. The source language is preserved.

[View LaTeX source](mathematical_model.tex)

![P0029 mathematical model, page 1 of 1](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## Scenario overview

A packing planner decides which candidate containers to open and assigns every item before its actual size is known. Each item must remain whole in one open container, and the same assignments apply across all size scenarios. Given joint size scenarios and their probabilities, the planner controls the capacity-overrun risk separately for each container rather than requiring every scenario to fit. Containers can face different sets of acceptable scenarios. The objective is to minimize fixed opening charges and item-assignment costs while meeting those individual risk limits.
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## Paper reference

This reference was prepared from DOI metadata and the publication sources below. Author names and the paper title are retained in their original language.

Wang, Shanshan; Li, Jinlin; Mehrotra, Sanjay. (2021). Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning. INFORMS Journal on Computing, 33(4), 1661–1677. [DOI: 10.1287/ijoc.2020.1010](https://doi.org/10.1287/ijoc.2020.1010)

```bibtex
@article{P0029,
  author = {Wang, Shanshan and Li, Jinlin and Mehrotra, Sanjay},
  title = {{Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning}},
  journal = {INFORMS Journal on Computing},
  year = {2021},
  volume = {33},
  number = {4},
  pages = {1661--1677},
  doi = {10.1287/ijoc.2020.1010},
  url = {https://doi.org/10.1287/ijoc.2020.1010}
}
```

Sources: [DOI / publication](https://doi.org/10.1287/ijoc.2020.1010) · [Crossref DOI metadata](https://api.crossref.org/works/10.1287/ijoc.2020.1010) · [INFORMS publisher](https://pubsonline.informs.org/doi/10.1287/ijoc.2020.1010)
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

Bins have the same physical capacity and item-specific assignment costs. Exchanging the contents of any two bins preserves all per-bin scenario probability requirements. The three cases have at least 1,000,000, 1,004,004, 1,008,016 direct decision variables, respectively.

```bash
python generator.py --tier large --common-bin-capacity --size 2000 --seed 20260291 --out generated
```

---

<a name="chinese"></a>

# 尺寸不确定时的开箱与物品分配

[English](#english) · [简体中文](#chinese)

**P0029** · 仓储、物流、供应链

**论文原名：** Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为中文 LaTeX 编译后的完整模型。点击页面可放大查看。

[查看中文 LaTeX 源文件](mathematical_model_CN.tex)

![数学模型，第 1 页，共 1 页](assets/mathematical_model_zh/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

装箱管理者要提前决定开启哪些候选箱子，以及每件物品放进哪个箱子，但物品的实际尺寸尚不确定。所有物品都必须完整装入一个已开启箱子，不能拆分或遗漏，分配方案在各种尺寸情景下保持不变。管理者利用给定的联合尺寸情景及其概率，分别控制每个箱子超过容量的风险，而不是要求所有情景都一定装得下。目标是在满足各箱风险要求的前提下，降低开箱固定费用与物品分配费用。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Shanshan; Li, Jinlin; Mehrotra, Sanjay. (2021). Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning. INFORMS Journal on Computing, 33(4), 1661–1677. [DOI: 10.1287/ijoc.2020.1010](https://doi.org/10.1287/ijoc.2020.1010)

```bibtex
@article{P0029,
  author = {Wang, Shanshan and Li, Jinlin and Mehrotra, Sanjay},
  title = {{Chance-Constrained Multiple Bin Packing Problem with an Application to Operating Room Planning}},
  journal = {INFORMS Journal on Computing},
  year = {2021},
  volume = {33},
  number = {4},
  pages = {1661--1677},
  doi = {10.1287/ijoc.2020.1010},
  url = {https://doi.org/10.1287/ijoc.2020.1010}
}
```

来源：[DOI / 出版页](https://doi.org/10.1287/ijoc.2020.1010) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1287/ijoc.2020.1010) · [INFORMS 期刊官网](https://pubsonline.informs.org/doi/10.1287/ijoc.2020.1010)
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

各箱的设备容量相同，物品分配成本随箱号而变。交换任意两个箱子的整套装箱方案，会保留每箱的情景概率约束。 三个大实例分别有至少 1,000,000, 1,004,004, 1,008,016 个直接决策变量。

```bash
python generator.py --tier large --common-bin-capacity --size 2000 --seed 20260291 --out generated
```
