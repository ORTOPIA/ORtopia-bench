# 市郊铁路与地铁的列车时刻和速度安排

[English](README.md) · **简体中文**

**P0154** · 城市轨道交通

**论文原名：** Train schedule optimization for commuter-metro networks

<!-- scenario-figure:start -->
## 场景图

![问题场景示意图](assets/scene_zh.png)
<!-- scenario-figure:end -->

<!-- benchmark:compiled-math:start -->
## 数学模型

以下为 LaTeX 编译后的完整数学模型，包含原稿中的符号说明、目标函数和约束。点击任意一页可放大查看。

[查看 LaTeX 原稿](mathematical_model.tex)

![P0154 数学模型，第 1 页，共 3 页](assets/mathematical_model/page-01.svg)

![P0154 数学模型，第 2 页，共 3 页](assets/mathematical_model/page-02.svg)

![P0154 数学模型，第 3 页，共 3 页](assets/mathematical_model/page-03.svg)

<!-- benchmark:compiled-math:end -->

<!-- benchmark:scenario-summary:start -->
## 场景概述

大档实例 H001 包含 315 个列车班次和 17 个运行区段。各班次在各区段的规定运行时间取自 `runtime`。牵引和制动切换时刻以整数秒计，须满足速度连续性、发车间隔以及固定闭塞和移动闭塞的安全条件。

铁路运营方需要在部分共线的市郊铁路与地铁网络中，协调普通车和直通车的发车顺序、运行时刻与速度变化。列车要满足给定区段运行时间、速度和加减速能力，并在共享资源上保持安全间隔。不同闭塞条件下还要考虑制动能力和运行重叠时的安全要求。运营方希望在这些条件下，让所有列车到达各自终点的时间总和尽可能小。
<!-- benchmark:scenario-summary:end -->

<!-- benchmark:paper-citation:start -->
## 论文引用

引用根据 DOI 元数据及下列出版来源整理，作者和论文题名保留原文。

Chai, Simin; Yin, Jiateng; D’Ariano, Andrea; Samà, Marcella; Tang, Tao. (2023). Train schedule optimization for commuter-metro networks. Transportation Research Part C: Emerging Technologies, 155, Article 104278. [DOI: 10.1016/j.trc.2023.104278](https://doi.org/10.1016/j.trc.2023.104278)

```bibtex
@article{P0154,
  author = {Chai, Simin and Yin, Jiateng and D'Ariano, Andrea and Sam{\`{a}}, Marcella and Tang, Tao},
  title = {{Train schedule optimization for commuter-metro networks}},
  journal = {Transportation Research Part C: Emerging Technologies},
  year = {2023},
  volume = {155},
  pages = {104278},
  doi = {10.1016/j.trc.2023.104278},
  url = {https://doi.org/10.1016/j.trc.2023.104278}
}
```

来源：[DOI / 出版页](https://doi.org/10.1016/j.trc.2023.104278) · [Crossref DOI 元数据](https://api.crossref.org/works/10.1016/j.trc.2023.104278)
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
