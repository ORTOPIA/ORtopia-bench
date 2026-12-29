# 泊位岸桥与船舶航速岸电安排

[English](README.md) · **简体中文**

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
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 小、中、大三档及实证数据，分别存放在 small、medium、large 和 real 目录 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在题目目录内运行 `python generator.py --help` 查看实例生成参数。求解程序位于 `solver_code/`，可行性检查入口是 [check_feasibility.py](solver_code/check_feasibility.py)。


<!-- benchmark:standard-submission:start -->
在仓库根目录用 [prepare.py](../../../prepare.py) 选择题号、规模和实例号。使用它输出的 `solution_template.json`。优先使用实例目录或 `solutions/<规模>/<实例号>/` 中的专用模板，其次使用[题目根模板](solution_template.json)。按模板填写决策，保留对应实例的哈希值。若模板带有 `template` 标记，请在提交前移除。
<!-- benchmark:standard-submission:end -->
