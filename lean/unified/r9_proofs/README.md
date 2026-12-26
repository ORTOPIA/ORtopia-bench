# R9 语义定理

本目录只包含受信的 Lean 定义、证明片段、目标命题、适用范围和参考文件摘要。检查时使用本次提交编译出的 `Submission.olean`，不读取任何往次的判分、日志或提交。请在发布包根目录使用 `python -B lean/evaluate.py P0534 your-model.json`。输入采用 `whole-model-1`。若提交含有不受支持的坐标映射，现有定理可能无法应用，检查器还会继续尝试其他证明。

`signatures.json` 的 `statement` 是本次必须通过的目标类型。每个片段都要在当前模型上重新编译，并且通过独立的 Lean 类型复检与公理审计。P0506 在把控制映到其正则版本前还要求原观察映射就是所选控制，避免覆盖提交中不同的公开决策。

查看 `effective_check.fixed.theorem_type` 和 `effective_check.fixed.scope`，即可核对证明对象和比较口径。按具体随机过程、积分和轨迹解释的双向方案等价记为 `equivalent-under-interpretation`，不会自动升级为未解释的同坐标整模等价。严格接口反例记为 `counterexample-needs-review`。例如 P0505 的逐路径非负与零测集外非负涉及不同的约定，仅在固定业务口径后才能使用反例作进一步判定。

若更新数学参考文件或证明，须同时复核相关定理的证明范围和锁文件。未通过的证明不会被充当反例。
