# P0459　单车服务请求接受、路径选择与等待决策问题

实例 `manhattan_pothole_dispatch`　|　最优解

## 求解方法

披露前无随机信息，首个能接收请求的决策位置只可能是仓库或两名早到客户之一。若到达晚于披露，提前到披露时点并免除其余早到服务给出上界。对每个起点、每种公布集合及其每个子集，动态规划精确求最短回库时间。三个起点均能提前就位，按状态固定同一最短后缀，取最佳共同起点。

## 结果

目标值为 5.304109589041096。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0459 real "manhattan_pothole_dispatch" --strict --solution "optimization_problem_sets/01a_freight_delivery/Stochastic-Request-Acceptance-And-Vehicle-Routing_TS_2019/solutions/real/manhattan_pothole_dispatch/optimal_solution.json"
```

输入文件 SHA-256 为 `fda37589860fbd5110c66317fa0ed95ac7295b9adbdb1ab0f54c1537b83b9eee`。
