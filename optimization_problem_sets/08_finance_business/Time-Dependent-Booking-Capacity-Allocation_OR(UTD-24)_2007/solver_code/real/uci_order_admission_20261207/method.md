# P0448　有限资源的动态估值与客户请求收益分配

实例 `uci_order_admission_20261207`　|　最优解

## 求解方法

以仿射价值函数构造主问题 P1 及其对偶 D1。对稀疏原始解核对流量平衡，对偶端逐端点验证仿射不等式，两侧目标相等。最优性范围为题设仿射主问题。

## 结果

目标值为 200930.83276267748。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0448 real "uci_order_admission_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Time-Dependent-Booking-Capacity-Allocation_OR(UTD-24)_2007/solutions/real/uci_order_admission_20261207/optimal_solution.json"
```

输入文件 SHA-256 为 `52fc4b9d3a5c9a211bcbf69f592ecc5fac3f52ae5b750c3e1e3500e456a80bef`。
