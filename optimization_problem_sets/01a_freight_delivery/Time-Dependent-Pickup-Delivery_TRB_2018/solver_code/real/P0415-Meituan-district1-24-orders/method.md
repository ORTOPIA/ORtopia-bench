# P0415　行驶速度随时间变化时的取送路线选择

实例 `P0415-Meituan-district1-24-orders`　|　上下界

## 求解方法

在速度曲线的累计里程坐标中枚举取送顺序。速度向上舍入至十亿分之一，跨段服务取整向下，得到乐观最早时间。同一已取、在车和末节点状态仅保留更早者。按客户子集取最早回程整秒下界，最多选五条互斥路线得收入上界。最终解按未舍入分数速度重算并重放。

## 结果

下界约为 209.90518100846，上界约为 209.933326，相对界宽为 0.013408431%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0415 real "P0415-Meituan-district1-24-orders" --strict --solution "optimization_problem_sets/01a_freight_delivery/Time-Dependent-Pickup-Delivery_TRB_2018/solutions/real/P0415-Meituan-district1-24-orders/bounds.json"
```

输入文件 SHA-256 为 `caacbe60f754e32b950c0200f76fd0c9263897eb1a5803ab10b86cfef3739d6a`。
