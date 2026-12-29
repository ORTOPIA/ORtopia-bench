# P0444　车队车辆运输分配与空载调位决策问题

实例 `stb_two_hopper_types`　|　最优解

## 求解方法

两期整数调运可行策略与逐个首期观测的有理线性对偶上界

1. 首期任务变量同时扣减起点车型和市场需求，空运列包含全部终点和原地等待。空车费按距离计。仅当里程不超过周运距才计入次期可用库存，在每个次期观测分别入账。首期收益乘次期样本数，每个次期收益计一次。
2. 末期空车调动无正收益且无延续价值，可用原地等待替代。末期载货同时受实际到车和市场订单限制。将首期出车等式放宽为不等式，取消整数性和跨分支重复状态一致性仅用于上界。任一原策略都能映入。
3. 逐行验证非负对偶价格，逐列用整数检查 Aᵀp≥10⁶c。故总分不超过所有 bᵀp 之和除以 10⁶、169 和 100。原核验器另行检查可行整数策略、剩余在途、状态一致性与显式决策。

## 结果

目标值为 4441850.641124261。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0444 real "stb_two_hopper_types" --strict --solution "optimization_problem_sets/01a_freight_delivery/Multitype-Fleet-Dispatch-And-Repositioning_IJOC(UTD-24)_2006/solutions/real/stb_two_hopper_types/optimal_solution.json"
```

输入文件 SHA-256 为 `6da4a8ee10912ca90b852c09c5b342f957b651b4e75db39ff7d87740e084c26e`。
