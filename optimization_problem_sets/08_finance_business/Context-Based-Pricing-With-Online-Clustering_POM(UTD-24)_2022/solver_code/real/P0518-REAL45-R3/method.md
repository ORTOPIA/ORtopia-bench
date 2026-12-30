# P0518　按商品情境定价，在线学习各商品所属的需求簇

实例 `P0518-REAL45-R3`　|　上下界

## 求解方法

逐商品全信息定价的解析上界与有限状态控制器的全期矩阵递推。

## 结果

下界约为 14304.826343，上界约为 14417.116376。相对界宽约为 0.78498%。完整精度见答案文件。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0518 real "P0518-REAL45-R3" --strict --solution "optimization_problem_sets/08_finance_business/Context-Based-Pricing-With-Online-Clustering_POM(UTD-24)_2022/solutions/real/P0518-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `a51e668cda48069bc0add0438c7253910569ddb2710f3c5ef1dc200b2d5e8030`。
