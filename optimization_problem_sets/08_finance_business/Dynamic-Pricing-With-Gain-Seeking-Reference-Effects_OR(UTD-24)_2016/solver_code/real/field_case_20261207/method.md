# P0499　具有趋利型参考价格效应的无限期定价

实例 `field_case_20261207`　|　上下界

## 求解方法

有理数凸分片线性 Bellman 上解，配合可行交替策略的精确几何级数求值。

## 结果

下界约为 14515.30938906，上界约为 14540.90260725。相对界宽约为 0.176319%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0499 real "field_case_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Pricing-With-Gain-Seeking-Reference-Effects_OR(UTD-24)_2016/solutions/real/field_case_20261207/bounds.json"
```

输入文件 SHA-256 为 `8aa120a0bf78327a78ebd2e2c3e117006a8e07458b55019351d3b10f6b0b2921`。
