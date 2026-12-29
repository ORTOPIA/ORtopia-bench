# P0416　在固定客运时刻周围安排加开货运列车

实例 `P0416-REAL45-R3`　|　上下界

## 求解方法

以已复算的 501 为下界。对所有总收益至少 507 的方案，按整数时隙影子价格逐段计算强制经过每个状态的收益上界，仅剔除不可能达到 507 的状态。完整保留乘客冲突、同向追踪和对向占用。剩余可达到 507 的系统不可行。收益在最优时可取整数，故上界为 506。

## 结果

下界约为 501，上界约为 506，相对界宽为 0.99800399%。端点以结果文件中的原始数值为准。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0416 real "P0416-REAL45-R3" --strict --solution "optimization_problem_sets/05_aviation_rail_maritime_ports/Extra-Freight-Train-Scheduling_TRB_2010/solutions/real/P0416-REAL45-R3/bounds.json"
```

输入文件 SHA-256 为 `73a0bc93bb0f12fc876887668a1bd4911c3c8f98acdd8e51cfba297e88a21f83`。
