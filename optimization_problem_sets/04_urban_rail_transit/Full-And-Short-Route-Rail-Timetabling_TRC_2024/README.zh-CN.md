# 全程与短线列车协同运营

[English](README.md) · **简体中文**

**P0158** · 城市轨道交通

**论文原名：** Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0158 数学模型，第 1 页，共 1 页](assets/mathematical_model/page-01.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

铁路运营商需要协同安排两个方向的全长与短交路列车，确定发车时间、服务类型和车底接续。乘客需求存在不同情景，有人等待全长列车，有人愿意先乘短交路再换乘；这些选择也受拥挤程度影响。未上车和需换乘的乘客持续保留目的地信息，车辆容量与可用车底有限。目标是在统一时刻表下，兼顾拥挤或低载客率、乘客积压以及车底使用量。
<!-- benchmark:scenario-summary:end -->


大档实例 I003 的 82 种客流情景共用时刻表和车队。将共同服务计划及分情景登乘分配编码为 `rail_boarding_plan`，检查器按情景概率复算期望费用。

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Wang, Fangsheng; Wang, Pengling; Zhu, Zixuan; Xu, Ruihua; Pan, Hanchuan; Bešinović, Nikola. (2024). Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior. Transportation Research Part C: Emerging Technologies, 169, Article 104855. [DOI: 10.1016/j.trc.2024.104855](https://doi.org/10.1016/j.trc.2024.104855)

```bibtex
@article{P0158,
  author = {Wang, Fangsheng and Wang, Pengling and Zhu, Zixuan and Xu, Ruihua and Pan, Hanchuan and Be{\v{s}}inovi{\'{c}}, Nikola},
  title = {{Robust optimization of train timetables with short-length and full-length services considering uncertain passenger volume and service choice behavior}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2024},
  volume = {169},
  pages = {104855},
  doi = {10.1016/j.trc.2024.104855},
  url = {https://doi.org/10.1016/j.trc.2024.104855}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2024.104855) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2024.104855)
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
