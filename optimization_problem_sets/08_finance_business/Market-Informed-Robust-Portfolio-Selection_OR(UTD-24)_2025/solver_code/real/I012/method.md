# P0074　利用历史配对信息选择稳健投资组合

实例 `I012`　|　上下界

## 求解方法

对投资组合与鲁棒辅助变量作精确代数验证，按模型的隐式锥约束核对可行性。区间来自同一 I012 的归档证书。本次未逐行重新读取全部 1,077,864,930 条记录，不能把本次代数复核视为对全部样本目标的独立重算。

## 结果

下界约为 0.010126198570014，上界约为 0.01012619868848，相对界宽为 1.1698989e-06%。端点以结果文件中的原始数值为准。

## 核验

不指定外部数据目录时只检查代数条件。逐行重算还需要完整的样本块。

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0074 real "I012" --strict --solution "optimization_problem_sets/08_finance_business/Market-Informed-Robust-Portfolio-Selection_OR(UTD-24)_2025/solutions/real/I012/bounds.json"
```

输入文件 SHA-256 为 `d0a447bc28f704f57fb3d2a08bab102e679959991932a1a23411e3b2eb44d082`。
