# 预约公交的乘客排队与车辆接续时刻

[English](README.md) · **简体中文**

**P0110** · 公交与共享出行运营

**论文原名：** Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands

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

大档实例 I003 安排 2,502 个班次，16 辆车共用同一车场，最长停留时间为 72 小时。目标是最小化等待时间和发车间隔偏差归一化后的加权和，再减去归一化后的加权车辆接续数。

预约公交运营者需要为既定往返班次安排各站到发时刻，并将班次衔接成有限车辆能够执行的任务链。乘客按预约优先、到达先后排队，容量不足时留到后续班次；实际上下客人数又会影响停站时间。方案必须同时满足车辆容量、班次间隔、运营结束时间和接续停场要求，确保所有乘客完成出行，并兼顾候车时间、班距稳定和有效车辆接续。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Cao, Zhichao; (Avi) Ceder, Avishai; Zhang, Silin. (2025). Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands. Transportation Research Part E: Logistics and Transportation Review, 200, Article 104202. [DOI: 10.1016/j.tre.2025.104202](https://doi.org/10.1016/j.tre.2025.104202)

```bibtex
@article{P0110,
  author = {Cao, Zhichao and (Avi) Ceder, Avishai and Zhang, Silin},
  title = {{Real-time scheduling optimization for autonomous public transport vehicles to meet booking demands}},
  journal = {Transportation Research Part E: Logistics and Transportation Review},
  year = {2025},
  volume = {200},
  pages = {104202},
  doi = {10.1016/j.tre.2025.104202},
  url = {https://doi.org/10.1016/j.tre.2025.104202}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.tre.2025.104202) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.tre.2025.104202)
<!-- benchmark:paper-citation:end -->

| 文件或目录 | 内容 |
| --- | --- |
| [paper.pdf](paper.pdf) | 来源论文 |
| [mathematical_model.tex](mathematical_model.tex) | 数学模型 |
| [generator.py](generator.py) | 实例生成入口 |
| [data_instances](data_instances/) | 按规模和实例号组织的输入数据 |
| [problem_description/with_symbols](problem_description/with_symbols) | 有符号问题描述，中英文 |
| [problem_description/without_symbols](problem_description/without_symbols) | 无符号问题描述，中英文 |
| [solver_code](solver_code) | 求解器及可行性检查 |

在仓库内的本题目录运行 `python generator.py --help` 查看生成参数。已发布的输入按规模和实例号存放在 `data_instances/` 下。用 `solver_code/check_feasibility.py` 核验解。


<!-- benchmark:standard-submission:start -->
优先使用 `solutions/<tier>/<case>/` 下的实例专用模板，未提供时使用题目根目录的 [solution_template.json](solution_template.json)。按模板填写决策。若含 `instance_sha256`，请填写当前实例文件的 SHA-256。提交前删除顶层 `template` 标记。
<!-- benchmark:standard-submission:end -->
