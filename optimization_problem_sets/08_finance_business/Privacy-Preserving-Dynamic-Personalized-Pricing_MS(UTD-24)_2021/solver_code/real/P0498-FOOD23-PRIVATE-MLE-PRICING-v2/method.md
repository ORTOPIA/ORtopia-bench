# P0498　动态定价

实例 `P0498-FOOD23-PRIVATE-MLE-PRICING-v2`　|　上下界

## 求解方法

将报价策略代入需求响应，递推剩余销售机会并累加净收入。将该策略的可行收益与同一输入的全局上界配对。

本条复用输入完全一致的存档求解证据。当前检查重算已给方案的可行性和可核验的目标部分。

## 结果

下界约为 4640.0336690248，上界约为 4674.3244201765，相对界宽为 0.73901945%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0498 real "P0498-FOOD23-PRIVATE-MLE-PRICING-v2" --strict --solution "optimization_problem_sets/08_finance_business/Privacy-Preserving-Dynamic-Personalized-Pricing_MS(UTD-24)_2021/solutions/real/P0498-FOOD23-PRIVATE-MLE-PRICING-v2/bounds.json"
```

输入文件 SHA-256 为 `6d2a9c41b35bfa9dd13f8bf19a3b367c0ab17fbe90fd5175425516f4fc3d0330`。
