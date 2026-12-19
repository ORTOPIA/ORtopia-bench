# 五份补交模型的整模复核

本入口重放 P0491、P0500、P0511、P0512 和 P0516 的数学复核。每份复核包含原提交、题面和参考公式的标识、Lean 证明及解释其业务含义的数学论证。输入文件采用 UTF-8，允许 LF 和 CRLF 换行。使用 Lean 4.8.0 及配套 mathlib，在已构建的 mathlib v4.8.0 项目目录里运行：

```sh
lake env python /path/to/frozen_supplements/replay.py P0516 formulation.json problem.md mathematical_model.tex
```

`lean_and_local_mathematical_review` 表示 Lean 已重新检查指定定理，整模结论结合对应题号的数学论证给出。`unmatched_supplement` 会列出有差异的输入，须为该提交另行验证。`unregistered_supplement` 表示题号由其他整模检查入口处理。
