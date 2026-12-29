# P0456　利润分成

实例 `P0456-real-contract-network-v2`　|　逐项最优解

## 求解方法

严格单峰性由逐段导数区间证明，再验证唯一内点根的括区、可行性与逐行价值上下界。

1. 记M=E(Ps)/2，a=M−w，z=w−f，t=β−a²，Q为式(18)，P为式(16)，L=σβ/t^(3/2)，h=zL/Q。式(21)即hP。Q′=−L、P′=−Q，故h′=(L/Q)(1−3za/t+h)。
2. 逐行以外向区间核验8β>9(M−f)²，得到t−3za=β+2a²−3(M−f)a>0，所以h严格增。供应商目标对w的导数为Q(1−γ−h)，无分成最优端点是h首次达1处或wUB。对原w₀向右扩1e−7并截至wUB的外包端点，若未到wUB，逐行验证h>1。
3. 令H=1−3za/t+h，S=HP−zQ。式(21)的导数是(L/Q)S。直接微分得S′=[−3a/t+3z(β+a²)/t²+(L/Q)H]P−(2−3za/t)Q。将每行外包区间分成16段，以IEEE754双精度逐运算向外扩一格，全部区间严格证S′<0。
4. 二分仅用于找括区。最终逐合同认证S(左)>0、S(右)<0，两端位于(f,wUB)，且0<h<1，故在完整原域存在唯一全局最优根。浮点候选对应w的外包在该根括区内。逐行下界取该候选真实值的下端，上界取整个根区间的价值上端。

## 结果

各分量保存在结果文件的 benchmark.value 中。

## 核验

在仓库根目录运行以下命令检查所附方案。可行性检查和全局最优性证明分别判断。

```sh
python tools/evaluate_solution.py P0456 real "P0456-real-contract-network-v2" --strict --solution "optimization_problem_sets/01b_warehousing_supply_chain_planning/Distributionally-Robust-Supply-Chain-Profit-Sharing_OR(UTD-24)_2018/solutions/real/P0456-real-contract-network-v2/optimal_solution.json"
```

输入文件 SHA-256 为 `684eba85818197ba7844c56eeda95b6031981d3b07cb5dc4d7cc2ce84ded6825`。
