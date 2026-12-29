# P0496　两家企业的时效性产品两期定价问题

实例 `barcelona_stay_capacity`　|　参考解

## 求解方法

对连续支撑内的每个价格用有理函数恒等式核查偏离，上端价格 1 及其概率原子单独验证。先证续期，再倒推首期。

1. 首期两类同价 a=179/216，独立私有容量使在轨成交者的一件型后验仍为 a。未售出历史双方都有货，次期报零为最佳反应。
2. 固定任何登记后验 b∈(0,1)，未售企业在 [b,1) 上 CDF 为 1−b/p，价格 1 有原子 b。已售而有货企业的 CDF 为 (1−b/p)/(1−b)，在 1 处无原子。逐项核查非减、端点、归一化与价格函数系数。内区任一报价的两方期望收益为 b。报 1 时，未售方获 b，已售而有货方仅得 b/2。报得更低至多获取报价，高于 1 无成交。由此覆盖全部纯策略及混合报价。
3. 首期报 a 的一件型期望收益 a，多件型期望收益 3a/2。高报必失首单且续期至多 a。低报成交，一件型至多 a，多件型至多 a+b，其中低报后验 b≤a/2。结合续期全域检查，任意两阶段单边偏离均无严格获利。按先验加权得到每家原式两期目标。

所列数值为均衡收益。

## 结果

参考值为 0.8996806412894376。该结果未作全局最优性声明。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0496 real "barcelona_stay_capacity" --strict --solution "optimization_problem_sets/08_finance_business/Dynamic-Pricing-With-Uncertain-Capacities_MS(UTD-24)_2023/solutions/real/barcelona_stay_capacity/reference_solution.json"
```

输入文件 SHA-256 为 `48960a164211a507772d143be2d42588d11a3c534bf22cf6e123e9d06258ce64`。
