# P0445　库存商品销售定价问题

实例 `field_case_20261207`　|　最优解

## 求解方法

连续时间动态规划验证，解析构造原始价格策略与价值上界。以65位区间算术包络目标。

1. 令m=基准价/弹性，r=基准周销量×exp(弹性−1)，强度λ(p)=r exp(1−p/m)。反函数收益率严格凹且在零强度连续。
2. 对剩余j件、u周置S_j=Σ_{i=0}^j(ru)^i/i!、V_j=m log S_j。V_0及V_j(0)均为0，Δ=V_j−V_{j−1}≥0。
3. 全域最大化λ(p)(p−Δ)，导数在p=m+Δ处从正变负，最大值mr S_{j−1}/S_j恰为V_j的时间导数。零库存时切断需求。
4. 累积收入加剩余价值对任意可行策略为上鞅，因计数强度有界、收益率有界且库存有限可取期望。所给反馈使漂移逐时为零，达到同一上界。

## 结果

目标值为 30.93834741812522。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0445 real "field_case_20261207" --strict --solution "optimization_problem_sets/08_finance_business/Deadline-Constrained-Dynamic-Inventory-Pricing_MS(UTD-24)_1994/solutions/real/field_case_20261207/optimal_solution.json"
```

输入文件 SHA-256 为 `f796e5471be4a339ad4311b72449861b24dfbdfc687e923e77d62cf0f0f92482`。
