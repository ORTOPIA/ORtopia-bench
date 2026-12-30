# P0440　现款与赊销报价

实例 `P0440-real-contract-network-v2`　|　逐项上下界

## 求解方法

将每个门店和商品分别与可用现金匹配，逐项比较现金价和账期价下的融资响应。为每组输入单独保存上下界。

## 结果

共 8102 项，每项的结果顺序与实例输入一致。

答案文件为 `bounds.json`。

## 核验

在仓库根目录运行以下命令。

```sh
python tools/evaluate_solution.py P0440 real "P0440-real-contract-network-v2" --strict --solution "optimization_problem_sets/08_finance_business/Trade-Credit-And-Inventory-Financing_MS(UTD-24)_2018/solutions/real/P0440-real-contract-network-v2/bounds.json"
```

输入文件 SHA-256 为 `ff36316c6bd63cc2a48f81f3c942eb5891c62fdb02ab43f3cdd5ad9436915315`。
