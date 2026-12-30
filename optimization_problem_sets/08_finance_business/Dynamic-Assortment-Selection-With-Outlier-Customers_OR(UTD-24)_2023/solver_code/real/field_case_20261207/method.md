# P0469　零售商商品组合选择与顾客展示安排问题

实例 `field_case_20261207`　|　最优解

## 求解方法

仅用训练期的品牌计数、未购买数和价格计算单品期望销售收入，选择一个固定品牌。用分离的留出数据评价，结果适用于论文的固定品牌实验。

## 结果

目标值为 0。

答案文件为 `optimal_solution.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0469 real "field_case_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Assortment-Selection-With-Outlier-Customers_OR(UTD-24)_2023/solutions/real/field_case_20261207/optimal_solution.json"
```

输入文件 SHA-256 为 `175ade8b0ea8a4f0fafdb3921b56d6e2c54d515d84c60280cf994b1abaefb4fb`。
