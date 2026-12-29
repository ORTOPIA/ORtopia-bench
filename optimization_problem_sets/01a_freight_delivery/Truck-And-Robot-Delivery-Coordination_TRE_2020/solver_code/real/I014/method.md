# P0177　卡车与配送机器人的共同出发和会合安排

实例 `I014`　|　最优解

## 求解方法

两层子集动态规划。给定起终点和卡车内部客户子集，以最短卡车时间与机器人时间的较大值计费。穷尽汇合点、机器人单客及全部内部子集，仓库只能在最后返回。各时长用整数平方根向下取整到万亿分之一秒，原核验以高精度根式重算上界。

## 结果

目标值为 3201.4590403703046。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0177 real "I014" --strict --solution "optimization_problem_sets/01a_freight_delivery/Truck-And-Robot-Delivery-Coordination_TRE_2020/solutions/real/I014/optimal_solution.json"
```

输入文件 SHA-256 为 `5bc6c47b651b08f1ec34407f5ce872766f42d4659b11d9c1bd886844a8f219fc`。
